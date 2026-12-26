import PaperII.HighRandomWide
import PaperII.HighPathCertified

/-! # Strict upper continuum targets for the first sentence

In the compact prefix use the wide stages for the small cube.
Every table on the larger cube descends along a variable coordinate
injection, with the identity projection on the prefix itself.
-/
namespace PaperII.HighRandom
open Neutral.Long PaperII.HighPath

theorem above (θ : K) (h : θ.IsInaccessible) :
    Product.Above θ PaperII.P := by
  exact wide (Rain.scheme θ) h (Rain.certified h)

end PaperII.HighRandom

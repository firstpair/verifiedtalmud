import VerifiedTalmud.Catalog
/-! 6:6:5. Forgotten. Forgot standing grain first. -/
namespace Talmud.ForgotStandingGrainFirst
open Catalog

def words : List String := ["הָא", "אִם", "שָׁכַח", "שִׁכְחָה.", "תִּיפְתָּר", "בְּשֶׁשָּׁכַח", "אֶת", "הַקָּמָה", "תְחִילָּה."]

abbrev forgotten4255 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["הָא", "אִם", "שָׁכַח", "שִׁכְחָה."]) ∧
    (forgotten4255 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 5 = ["תִּיפְתָּר", "בְּשֶׁשָּׁכַח", "אֶת", "הַקָּמָה", "תְחִילָּה."]) ∧
    (forgotten4255 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ForgotStandingGrainFirst

import VerifiedTalmud.Catalog
/-! 80b:1. The first flag marks a date by the kingdom’s era, the second that Rabbi Meir’s view is followed; on his view only the kingdom’s dating suffices. ר"מ is Rabbi Meir. The first flag marks a date by the local official, the second an otherwise valid writing; the Rabbis hold she is divorced. -/
namespace Talmud.DateByTheGuardsman
open Catalog

def words : List String := ["זו", "דברי", "ר\"מ", "אבל", "חכמים", "אומרים", "אפילו", "לא", "כתב", "אלא", "לשם", "סנטר", "שבעיר", "הרי", "זו", "מגורשת"]

abbrev divorced (dateByKingdom meirView : Bool) := dateByKingdom || !meirView
abbrev rabbisAccept (dateByLocalOfficial validWriting : Bool) := dateByLocalOfficial && validWriting

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 0).take 3 = ["זו", "דברי", "ר\"מ"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 3).take 4 = ["אבל", "חכמים", "אומרים", "אפילו"]) ∧
    (divorced d true = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 10).take 6 = ["לשם", "סנטר", "שבעיר", "הרי", "זו", "מגורשת"]) ∧
    (rabbisAccept true v = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.DateByTheGuardsman

import VerifiedTalmud.Catalog
/-! 51b:9–10. The first flag marks a priest’s daughter, the second that she was betrothed rather than married. The verse speaks of a betrothed young woman; a married one is strangled. Rabbi Yishmael is the Tanna rabbi-yishmael-b-elisha. The first flag marks an Israelite’s daughter, the second betrothal. The verse took the Israelite’s daughter out of the general rule for stoning only when betrothed, so the priest’s daughter taken out for burning is likewise the betrothed one. -/
namespace Talmud.BetrothedPriestsDaughterBurned
open Catalog

def paragraph9 : List String := ["מאי", "רבי", "ישמעאל", "דתניא", "(ויקרא", "כא,", "ט)", "ובת", "[איש]", "כהן", "כי", "תחל", "לזנות", "בנערה", "והיא", "ארוסה", "הכתוב", "מדבר"]
def paragraph10 : List String := ["אתה", "אומר", "בנער'", "והיא", "ארוסה", "או", "אינו", "אלא", "אפי'", "נשואה", "ת\"ל", "(ויקרא", "כא,", "יח)", "איש", "אשר", "ינאף", "את", "אשת", "רעהו", "מות", "יומת", "הנואף", "והנואפת", "הכל", "היו", "בכלל", "הנואף", "והנואפת", "הוציא", "הכתוב", "בת", "ישראל", "בסקילה", "ובת", "כהן", "בשריפה", "מה", "כשהוציא", "הכתוב", "את", "בת", "ישראל", "לסקילה", "ארוסה", "ולא", "נשואה", "אף", "כשהוציא", "הכתוב", "בת", "כהן", "לשריפה", "ארוסה", "ולא", "נשואה"]

def words : List String := paragraph9 ++ paragraph10
abbrev burned (priestsDaughter betrothed : Bool) : Bool := priestsDaughter && betrothed
abbrev stoned (israelite betrothed : Bool) : Bool := israelite && betrothed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 1).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 13).take 5 = ["בנערה", "והיא", "ארוסה", "הכתוב", "מדבר"]) ∧
    (burned true b = b ∧ burned false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 47).take 8 = ["הוציא", "הכתוב", "בת", "ישראל", "בסקילה", "ובת", "כהן", "בשריפה"]) ∧
    (stoned true b = b ∧ stoned false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BetrothedPriestsDaughterBurned

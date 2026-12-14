import VerifiedTalmud.Catalog
/-! 10a:5. The first flag marks testimony about oneself, the second about one’s property; a person is a relative to himself but not to his property, so testimony about his ox counts. The first flag marks that the owner testifies, the second that the testimony is split as with one’s wife; once he is not a relative to his property, his word joins another witness against the man and the ox. -/
namespace Talmud.ClosestToHimselfNotHisOx
open Catalog

def words : List String := ["הא", "תו", "למה", "לי", "היינו", "הך", "משום", "דקא", "בעי", "בעיא", "עלויה", "דבעי", "רבא", "פלוני", "רבע", "שורי", "מהו", "מי", "אמרינן", "אדם", "קרוב", "אצל", "עצמו", "ואין", "אדם", "קרוב", "אצל", "ממונו", "או", "דילמא", "אמרינן", "אדם", "קרוב", "אצל", "ממונו", "בתר", "דבעיא", "הדר", "פשטה", "אדם", "קרוב", "אצל", "עצמו", "ואין", "אדם", "קרוב", "אצל", "ממונו:"]

abbrev testimonyCounts (aboutSelf aboutProperty : Bool) := !aboutSelf || aboutProperty
abbrev oxCondemned (ownerTestifies splitTestimony : Bool) := ownerTestifies && splitTestimony

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 11).take 2 = ["דבעי", "רבא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 19).take 9 = ["אדם", "קרוב", "אצל", "עצמו", "ואין", "אדם", "קרוב", "אצל", "ממונו"]) ∧
    (testimonyCounts true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 13).take 4 = ["פלוני", "רבע", "שורי", "מהו"]) ∧
    (oxCondemned true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ClosestToHimselfNotHisOx

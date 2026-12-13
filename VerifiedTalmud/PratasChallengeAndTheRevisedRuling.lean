import VerifiedTalmud.Catalog
/-! 33b:10. Rav Dimi’s account distinguishes Rabbi’s initial ruling with the Sages from his return to Rabban Shimon ben Gamliel’s view after the question about judicial authority. Only the latter named view changes from unselected to selected in this record. With the precedent fixed to Rabban Shimon ben Gamliel, agreement about whether it was followed identifies the same stage of Rabbi’s reported decision. -/
namespace Talmud.PratasChallengeAndTheRevisedRuling
open Catalog

def words : List String := ["אמר", "רב", "יוסף", "ניחזי", "אנן", "דכי", "אתא", "רב", "דימי", "אמר", "מעשה", "ועשה", "רבי", "כדברי", "חכמים", "אמר", "לפניו", "רבי", "פרטא", "בנו", "של", "רבי", "אלעזר", "בן", "פרטא", "בן", "בנו", "של", "ר'", "פרטא", "הגדול", "אם", "כן", "מה", "כח", "בית", "דין", "יפה", "וחזר", "רבי", "ועשה", "כרבן", "שמעון", "בן", "גמליאל"]

def follows (after : Bool) (p : Person) := after = true ∧ p = «rabban-shimon-b-gamliel-(ii)»

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 1).take 2 = ["רב", "יוסף"]) else
  if p = «rav-dimi» then decide ((words.drop 7).take 2 = ["רב", "דימי"]) else
  if p = «rabi» then decide ((words.drop 12).take 1 = ["רבי"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 41).take 4 = ["כרבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (p : Person) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-dimi» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 11).take 4 = ["ועשה", "רבי", "כדברי", "חכמים"] ∧
     (words.drop 31).take 7 = ["אם", "כן", "מה", "כח", "בית", "דין", "יפה"] ∧
     (words.drop 38).take 7 = ["וחזר", "רבי", "ועשה", "כרבן", "שמעון", "בן", "גמליאל"]) ∧
    ((¬ follows false p ∧ follows true p) ↔ p = «rabban-shimon-b-gamliel-(ii)») := by
  refine ⟨by decide, ?_⟩
  simp [follows]

theorem consequence (a b : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-dimi» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 31).take 7 = ["אם", "כן", "מה", "כח", "בית", "דין", "יפה"] ∧
     (words.drop 38).take 7 = ["וחזר", "רבי", "ועשה", "כרבן", "שמעון", "בן", "גמליאל"]) ∧
    ((follows a «rabban-shimon-b-gamliel-(ii)» ↔ follows b «rabban-shimon-b-gamliel-(ii)») ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> unfold follows <;> decide

end Talmud.PratasChallengeAndTheRevisedRuling

import VerifiedTalmud.Catalog
/-! 108a:5. Rav Naḥman bar Yitzḥak’s answer to Mar son of Ravina leaves a factual question. In a test of the two concerns raised here, resolving the odor question changes the outcome precisely when skin is already present. With the existence of skin conceded, two proposed resolutions of the remaining factual question produce the same result exactly when they agree about odor. The model does not issue a ruling on writing tefillin. -/
namespace Talmud.ElijahAndTheRemainingQuestionAboutFishSkin
open Catalog

def words : List String := ["בעא", "מיניה", "מר", "בריה", "דרבינא", "מרב", "נחמן", "בר", "יצחק", "מהו", "לכתוב", "תפילין", "על", "גבי", "עור", "של", "דג", "טהור", "א\"ל", "אם", "יבא", "אליהו", "ויאמר", "מאי", "אם", "יבא", "אליהו", "ויאמר", "אילימא", "אי", "דאית", "ליה", "עור", "אי", "דלית", "ליה", "עור", "הא", "חזינן", "דאית", "ליה", "עור", "ועוד", "התנן", "עצמות", "הדג", "ועורו", "מצילין", "באהל", "המת", "אלא", "אם", "יבא", "אליהו", "ויאמר", "אי", "פסקא", "זוהמא", "מיניה", "אי", "לא", "פסקא", "זוהמא", "מיניה:"]

def passes (hasSkin odorGone : Bool) := hasSkin && odorGone

def inPassage (p : Person) : Bool :=
  if p = «mar-b-ravina» then decide ((words.drop 2).take 3 = ["מר", "בריה", "דרבינא"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 5).take 4 = ["מרב", "נחמן", "בר", "יצחק"]) else
  if p = «elijah» then decide ((words.drop 21).take 1 = ["אליהו"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «mar-b-ravina» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 37).take 5 = ["הא", "חזינן", "דאית", "ליה", "עור"] ∧
     (words.drop 55).take 9 = ["אי", "פסקא", "זוהמא", "מיניה", "אי", "לא", "פסקא", "זוהמא", "מיניה:"]) ∧
    (passes s true ≠ passes s false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a b : Bool) :
    (inPassage «mar-b-ravina» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 44).take 6 = ["עצמות", "הדג", "ועורו", "מצילין", "באהל", "המת"] ∧
     (words.drop 50).take 5 = ["אלא", "אם", "יבא", "אליהו", "ויאמר"]) ∧
    (passes true a = passes true b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ElijahAndTheRemainingQuestionAboutFishSkin

import VerifiedTalmud.Catalog
/-! 75b:2. Restrict this comparison to the proposed classification of salting food. Rav Ashi narrows the affirmative view to preservation for a journey. Thus the reported disagreement survives only for food prepared for travel. Treat salting and tanning as one category in a list originally containing both. Exactly one added category restores the original count, as in the proposal to add ruling lines. -/
namespace Talmud.HunaAndThePurposeOfSalting
open Catalog

def words : List String := ["והמולחו", "והמעבדו:", "היינו", "מולח", "והיינו", "מעבד", "ר'", "יוחנן", "ור\"ל", "דאמרי", "תרוייהו", "אפיק", "חד", "מינייהו", "ועייל", "שירטוט", "אמר", "רבה", "בר", "רב", "הונא", "האי", "מאן", "דמלח", "בישרא", "חייב", "משום", "מעבד", "רבא", "אמר", "אין", "עיבוד", "באוכלין", "אמר", "רב", "אשי", "ואפילו", "רבה", "בר", "רב", "הונא", "לא", "אמר", "אלא", "דקא", "בעי", "ליה", "לאורחא", "אבל", "לביתא", "לא", "משוי", "איניש", "מיכליה", "עץ:"]

def classifies (allows food travel : Bool) := allows && food && travel

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 17).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  if p = «rava» then decide ((words.drop 28).take 1 = ["רבא"]) else
  if p = «rav-ashi» then decide ((words.drop 34).take 2 = ["רב", "אשי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 8).take 1 = ["ור\"ל"]) else
  false

theorem textualCase (f t : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 21).take 7 = ["האי", "מאן", "דמלח", "בישרא", "חייב", "משום", "מעבד"] ∧
     (words.drop 30).take 3 = ["אין", "עיבוד", "באוכלין"] ∧
     (words.drop 43).take 5 = ["אלא", "דקא", "בעי", "ליה", "לאורחא"]) ∧
    (classifies true f t ≠ classifies false f t ↔ f = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases t <;> decide

theorem consequence (n k : Nat) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 2).take 4 = ["היינו", "מולח", "והיינו", "מעבד"] ∧
     (words.drop 11).take 5 = ["אפיק", "חד", "מינייהו", "ועייל", "שירטוט"]) ∧
    (2 ≤ n → (n-1+k = n ↔ k = 1)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HunaAndThePurposeOfSalting

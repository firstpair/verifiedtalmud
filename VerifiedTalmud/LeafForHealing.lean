import VerifiedTalmud.Catalog
/-! 100a:11–12. One reads the word as unlocking the upper mouth and the other the lower. The text does not say which sage holds which, only that they differ. Reading 1, Ḥizkiyya: the mouth of the mute. Reading 2, bar Kappara: the mouth of barren women. Reading 3, Rabbi Yoḥanan: actual medicine, which Rabbi Shmuel bar Naḥmani explains as beauty of countenance. Ḥizkiyya is taken as the son of Rabbi Ḥiyya. -/
namespace Talmud.LeafForHealing
open Catalog

def paragraph11 : List String := ["מאי", "ועלהו", "לתרופה", "ר'", "יצחק", "בר", "אבודימי", "ורב", "חסדא", "חד", "אמר", "להתיר", "פה", "של", "מעלה", "וחד", "אמר", "להתיר", "פה", "של", "מטה"]
def paragraph12 : List String := ["איתמר", "(נמי)", "חזקיה", "אמר", "להתיר", "פה", "אילמין", "בר", "קפרא", "אמר", "להתיר", "פה", "עקרות", "ר'", "יוחנן", "אמר", "לתרופה", "ממש", "מאי", "לתרופה", "ר'", "שמואל", "בר", "נחמני", "אמר", "לתואר", "פנים", "של", "בעלי", "הפה"]

def words : List String := paragraph11 ++ paragraph12
abbrev differ (firstSaysUpper secondSaysUpper : Bool) := firstSaysUpper != secondSaysUpper
abbrev reading (p : Person) : Nat := if p = «hizkiyah-b-hiyya» then 1 else if p = «bar-kappara» then 2 else if p = «rabbi-yochanan-b-napacha» then 3 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-avudimi» then decide ((words.drop 4).take 3 = ["יצחק", "בר", "אבודימי"]) else
  if p = «rav-chisda» then decide ((words.drop 7).take 2 = ["ורב", "חסדא"]) else
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 23).take 2 = ["חזקיה", "אמר"]) else
  if p = «bar-kappara» then decide ((words.drop 28).take 2 = ["בר", "קפרא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 35).take 3 = ["יוחנן", "אמר", "לתרופה"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 42).take 3 = ["שמואל", "בר", "נחמני"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-yitzhak-b-avudimi» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «bar-kappara» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 9).take 12 = ["חד", "אמר", "להתיר", "פה", "של", "מעלה", "וחד", "אמר", "להתיר", "פה", "של", "מטה"]) ∧
    (differ a b = true ↔ a = !b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «rav-yitzhak-b-avudimi» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «bar-kappara» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 23).take 11 = ["חזקיה", "אמר", "להתיר", "פה", "אילמין", "בר", "קפרא", "אמר", "להתיר", "פה", "עקרות"] ∧
     (words.drop 37).take 2 = ["לתרופה", "ממש"]) ∧
    (reading «hizkiyah-b-hiyya» = 1 ∧ reading «bar-kappara» = 2 ∧ reading «rabbi-yochanan-b-napacha» = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeafForHealing

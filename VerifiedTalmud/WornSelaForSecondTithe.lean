import VerifiedTalmud.Catalog
/-! 52b:10–13. Take a coin worth three units with a face value of four: it is exchanged at its worth and used for redemption as a good coin. Worth is counted in perutot. Less than one is redeemed on coins already used. -/
namespace Talmud.WornSelaForSecondTithe
open Catalog

def paragraph10 : List String := ["ונותנה", "למעשר", "שני", "ואינו", "חושש", "שאינו", "אלא", "נפש", "רעה:", "אמר", "רב", "פפא", "ש\"מ", "האי", "מאן", "דמוקים", "אזוזי", "מיקרי", "נפש", "רעה", "והני", "מילי", "הוא", "דסגי", "להו"]
def paragraph11 : List String := ["מסייע", "ליה", "לחזקיה", "דאמר", "חזקיה", "בא", "לפורטה", "פורטה", "בשויה", "בא", "לחללה", "מחללה", "ביפה"]
def paragraph12 : List String := ["מאי", "קאמר", "הכי", "קאמר", "אע\"פ", "כשבא", "לפורטה", "פורטה", "בשויה", "כשהוא", "מחללה", "מחללה", "ביפה"]
def paragraph13 : List String := ["למימרא", "דסבר", "חזקיה", "דמזלזלינן", "במעשר", "שני", "והאמר", "חזקיה", "מעשר", "שני", "שאין", "בו", "שוה", "פרוטה", "אומר", "הוא", "וחומשו", "מחולל", "על", "מעות", "הראשונות", "לפי", "שאי", "אפשר", "לו", "לאדם", "לצמצם", "מעותיו"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev rate (redeeming : Bool) (worth face : Nat) : Nat := if redeeming then face else worth
abbrev needsNewCoins (worth : Nat) : Bool := decide (worth ≥ 1)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 10).take 2 = ["רב", "פפא"]) else
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 29).take 1 = ["חזקיה"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 30).take 8 = ["בא", "לפורטה", "פורטה", "בשויה", "בא", "לחללה", "מחללה", "ביפה"]) ∧
    (rate false 3 4 = 3 ∧ rate true 3 4 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 59).take 6 = ["מעשר", "שני", "שאין", "בו", "שוה", "פרוטה"]) ∧
    (needsNewCoins 0 = false ∧ needsNewCoins 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WornSelaForSecondTithe

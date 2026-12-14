import VerifiedTalmud.Catalog
/-! 123a:6–7. Compare the goldsmith’s hammer with the spice hammer. The reading that includes the latter also includes the former by the explicit inference. The spice reading covers both. Rabbi Yoḥanan’s narrower reading changes exactly when the hammer type changes. -/
namespace Talmud.HammerOwnerCare
open Catalog

def paragraph6 : List String := ["איתמר", "ר'", "חייא", "בר", "אבא", "אמר", "ר'", "יוחנן", "קורנס", "של", "זהבים", "שנינו", "רב", "שמן", "בר", "אבא", "אמר", "קורנס", "של", "בשמים", "שנינו"]
def paragraph7 : List String := ["מאן", "דאמר", "דבשמים", "כ\"ש", "דזהבים", "מאן", "דאמר", "של", "זהבים", "אבל", "דבשמים", "קפיד", "עלייהו:"]

def words : List String := paragraph6 ++ paragraph7
abbrev covered (p : Person) (spices : Bool) := !spices || decide (p = «rav-shemen-bar-abba»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 2).take 1 = ["חייא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 1 = ["יוחנן"]) else
  if p = «rav-shemen-bar-abba» then decide ((words.drop 13).take 1 = ["שמן"]) else
  false

theorem textualCase (spices : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-shemen-bar-abba» = true ∧
     (words.drop 8).take 4 = ["קורנס", "של", "זהבים", "שנינו"] ∧
     (words.drop 17).take 4 = ["קורנס", "של", "בשמים", "שנינו"]) ∧
    (covered «rabbi-yochanan-b-napacha» spices ≠ covered «rav-shemen-bar-abba» spices ↔ spices = true) := by
  refine ⟨by decide, ?_⟩
  cases spices <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-shemen-bar-abba» = true ∧
     (words.drop 21).take 5 = ["מאן", "דאמר", "דבשמים", "כ\"ש", "דזהבים"] ∧
     (words.drop 30).take 4 = ["אבל", "דבשמים", "קפיד", "עלייהו:"]) ∧
    ((covered «rabbi-yochanan-b-napacha» a ≠ covered «rabbi-yochanan-b-napacha» b ∧ covered «rav-shemen-bar-abba» a = covered «rav-shemen-bar-abba» b) ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.HammerOwnerCare

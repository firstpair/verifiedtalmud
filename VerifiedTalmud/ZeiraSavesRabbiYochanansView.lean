import VerifiedTalmud.Catalog
/-! 46a:4–5. The first flag marks money on the wagon now, the second money on it during twilight. Rabbi Zeira limits the mishna to a wagon that had no money all twilight, so Rabbi Yoḥanan’s rule of set-aside objects still holds. Rabbi Yehoshua ben Levi reports that Rabbi (Yehuda HaNasi) ruled on a candelabrum as Rabbi Shimon ruled on a lamp; the Gemara offers two readings of the report and leaves the dilemma unresolved, modeled as two open readings. -/
namespace Talmud.ZeiraSavesRabbiYochanansView
open Catalog

def paragraph4 : List String := ["הא", "אין", "עליה", "מעות", "שריא", "ואע\"ג", "דהוו", "עליה", "ביה\"ש", "א\"ר", "זירא", "תהא", "משנתינו", "שלא", "היו", "עליה", "מעות", "כל", "ביה\"ש", "שלא", "לשבור", "דבריו", "של", "ר'", "יוחנן"]
def paragraph5 : List String := ["א\"ר", "יהושע", "בן", "לוי", "פעם", "אחת", "הלך", "רבי", "לדיוספרא", "והורה", "במנורה", "כר'", "שמעון", "בנר", "איבעיא", "להו", "הורה", "במנורה", "כר'", "שמעון", "בנר", "להיתרא", "או", "דילמא", "הורה", "במנורה", "לאיסורא", "וכר'", "שמעון", "בנר", "להיתרא", "תיקו"]

def words : List String := paragraph4 ++ paragraph5
abbrev wagonMovable (moneyNow moneyAtTwilight : Bool) : Bool := !moneyNow && !moneyAtTwilight
abbrev settled (readings : Nat) : Bool := readings == 1

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 10).take 1 = ["זירא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 24).take 1 = ["יוחנן"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 26).take 3 = ["יהושע", "בן", "לוי"]) else
  if p = «rabi» then decide ((words.drop 32).take 1 = ["רבי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 37).take 1 = ["שמעון"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabi» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 13).take 5 = ["שלא", "היו", "עליה", "מעות", "כל"]) ∧
    (wagonMovable false false = true ∧ wagonMovable false t = (!t)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabi» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 56).take 1 = ["תיקו"]) ∧
    (settled 2 = false ∧ settled 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ZeiraSavesRabbiYochanansView

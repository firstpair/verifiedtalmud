import VerifiedTalmud.Catalog
/-! 39a:1–2. The flags say the time of her cycle arrived, that she examined herself, and that she was in hiding, as Rabbi Meir allows. Outside the time of her cycle she is pure whether or not she examined herself. When the time of her cycle arrived and she did not examine herself she is impure; for Rabbi Meir not if she was hiding, since fear drives away the blood. -/
namespace Talmud.FearDispelsTheBlood
open Catalog

def paragraph1 : List String := ["ישבה", "לה", "ולא", "בדקה", "שגגה", "נאנסה", "הזידה", "ולא", "בדקה", "טהורה"]
def paragraph2 : List String := ["הגיע", "שעת", "וסתה", "ולא", "בדקה", "הרי", "זו", "טמאה", "ר\"מ", "אומר", "אם", "היתה", "במחבא", "והגיע", "שעת", "וסתה", "ולא", "בדקה", "הרי", "זו", "טהורה", "מפני", "שחרדה", "מסלקת", "את", "הדמים"]

def words : List String := paragraph1 ++ paragraph2
abbrev impure (cycleTime examined inHiding : Bool) := cycleTime && !examined && !inHiding

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 18).take 5 = ["ר\"מ", "אומר", "אם", "היתה", "במחבא"]) else
  false

theorem textualCase (e h : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 7 = ["ישבה", "לה", "ולא", "בדקה", "שגגה", "נאנסה", "הזידה"]) ∧
    (impure false e h = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases h <;> decide

theorem consequence (c e h : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 31).take 5 = ["מפני", "שחרדה", "מסלקת", "את", "הדמים"]) ∧
    (impure c e h = true ↔ c = true ∧ e = false ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases e <;> cases h <;> decide

end Talmud.FearDispelsTheBlood

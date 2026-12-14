import VerifiedTalmud.Catalog
/-! 2b:2–3. They read the verse as speaking of the messianic era; then it teaches about a sukka only through an extra word. The flags mark the messianic reading and an extra word. The verse says sukka rather than canopy, so it teaches two matters: its plain sense and that a sukka is for shade. Rabbi Zeira here is the Amora of the Bavli. -/
namespace Talmud.SukkaForShadeTwoLessons
open Catalog

def paragraph2 : List String := ["כרבי", "זירא", "נמי", "לא", "אמרי", "ההוא", "לימות", "המשיח", "הוא", "דכתיב"]
def paragraph3 : List String := ["ור'", "זירא", "א\"כ", "לימא", "קרא", "וחופה", "תהיה", "לצל", "יומם", "ומאי", "וסוכה", "תהיה", "לצל", "יומם", "שמעת", "מינה", "תרתי"]

def words : List String := paragraph2 ++ paragraph3
abbrev literalSukkah (messianicOnly extraWord : Bool) := !messianicOnly || extraWord
abbrev lessons (plain halakhic : Nat) : Nat := plain + halakhic

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 2 = ["כרבי", "זירא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 5).take 4 = ["ההוא", "לימות", "המשיח", "הוא"]) ∧
    (literalSukkah true e = e ∧ literalSukkah false e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rav-zera» = true ∧
     (words.drop 24).take 3 = ["שמעת", "מינה", "תרתי"]) ∧
    (lessons 1 1 = 2 ∧ lessons a b = b + a) := by
  refine ⟨by decide, ?_⟩
  unfold lessons
  omega

end Talmud.SukkaForShadeTwoLessons

import VerifiedTalmud.Catalog
/-! 63b:7–8. Use the layout described by the commentary. With zero gap from the midline, the southern face lies on that line and the altar extends north. The geometric explanation uses the precise alignment of the south side with the midpoint. Any positive gap would move that face away from it. -/
namespace Talmud.TheSouthernSideAndTheCourtyardMidline
open Catalog

def paragraph7 : List String := ["כשאתה", "אומר", "אל", "פני", "ה'", "במערב", "היכן", "קיימת", "אל", "פני", "המזבח", "וכשאתה", "אומר", "אל", "פני", "המזבח", "בדרום", "קיימת", "לפני", "ה'"]
def paragraph8 : List String := ["בדרום", "היכן", "קיימת", "אמר", "רב", "אשי", "קסבר", "האי", "תנא", "כוליה", "מזבח", "בצפון", "קאי:"]

def words : List String := paragraph7 ++ paragraph8
abbrev south128 (mid offset : Nat) := mid + offset

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 24).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (m width : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 11).take 9 = ["וכשאתה", "אומר", "אל", "פני", "המזבח", "בדרום", "קיימת", "לפני", "ה'"] ∧
     (words.drop 23).take 10 = ["אמר", "רב", "אשי", "קסבר", "האי", "תנא", "כוליה", "מזבח", "בצפון", "קאי:"]) ∧
    (south128 m 0 = m ∧ (0 < width → m < south128 m 0 + width)) := by
  refine ⟨by decide, ?_⟩
  unfold south128
  omega

theorem consequence (m g : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 20).take 3 = ["בדרום", "היכן", "קיימת"]) ∧
    (south128 m g = m ↔ g = 0) := by
  refine ⟨by decide, ?_⟩
  unfold south128
  omega

end Talmud.TheSouthernSideAndTheCourtyardMidline

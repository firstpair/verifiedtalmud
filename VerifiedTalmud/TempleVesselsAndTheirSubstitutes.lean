import VerifiedTalmud.Catalog
/-! 26b:1–2. Every vessel had a second and a third substitute, so the vessels kept are three times the originals. The first flag marks an altar, the second the time after the festival. All vessels were immersed except the golden and bronze altars. The mishna’s ר״א is not named here, since the abbreviation could be Eliezer or Elazar. -/
namespace Talmud.TempleVesselsAndTheirSubstitutes
open Catalog

def paragraph1 : List String := ["שלא", "תגעו", "בשלחן"]
def paragraph2 : List String := ["כל", "הכלים", "שהיו", "במקדש", "יש", "להם", "שניים", "ושלישים", "שאם", "נטמאו", "הראשונים", "יביאו", "שניים", "תחתיהן", "כל", "הכלים", "שהיו", "במקדש", "טעונין", "טבילה", "חוץ", "ממזבח", "הזהב", "ומזבח", "הנחשת", "מפני", "שהן", "כקרקע", "דברי", "ר\"א", "וחכ\"א", "מפני", "שהן", "מצופין:"]

def words : List String := paragraph1 ++ paragraph2
abbrev setsKept (originals : Nat) : Nat := 3 * originals
abbrev immersed (isAltar afterFestival : Bool) : Bool := afterFestival && !isAltar

theorem textualCase (n : Nat) :
    ((words.drop 7).take 4 = ["יש", "להם", "שניים", "ושלישים"]) ∧
    (setsKept n = n + 2 * n) := by
  refine ⟨by decide, ?_⟩
  unfold setsKept
  omega

theorem consequence (f : Bool) :
    ((words.drop 21).take 7 = ["טעונין", "טבילה", "חוץ", "ממזבח", "הזהב", "ומזבח", "הנחשת"]) ∧
    (immersed true f = false ∧ immersed false f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TempleVesselsAndTheirSubstitutes

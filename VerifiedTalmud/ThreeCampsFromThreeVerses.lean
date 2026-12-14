import VerifiedTalmud.Catalog
/-! 68a:6–8. The first “outside the camp” is the plain verse; the seemingly superfluous verse about the community’s bull adds a second camp. The verse about removing the ashes adds a third camp, so the bull is burned outside three camps. -/
namespace Talmud.ThreeCampsFromThreeVerses
open Catalog

def paragraph6 : List String := ["והתם", "מנא", "לן", "דתניא", "(ויקרא", "ד,", "יב)", "והוציא", "את", "כל", "הפר", "חוץ", "לשלש", "מחנות"]
def paragraph7 : List String := ["אתה", "אומר", "חוץ", "לשלש", "מחנות", "או", "אינו", "אלא", "חוץ", "למחנה", "אחת", "כשהוא", "אומר", "בפר", "העדה", "אל", "מחוץ", "למחנה", "שאין", "ת\"ל", "שהרי", "כבר", "נאמר", "(ויקרא", "ד,", "כא)", "ושרף", "אותו", "כאשר", "שרף", "את", "הפר", "הראשון", "ומה", "ת\"ל", "אל", "מחוץ", "למחנה", "ליתן", "לו", "מחנה", "שניה"]
def paragraph8 : List String := ["וכשהוא", "אומר", "מחוץ", "למחנה", "בדשן", "שאין", "ת\"ל", "שהרי", "כבר", "נאמר", "(ויקרא", "ד,", "יב)", "אל", "שפך", "הדשן", "תן", "לו", "מחנה", "שלישית"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev secondCamp : Nat := 1 + 1
abbrev campsFromVerses : Nat := 1 + 1 + 1

theorem textualCase (s : Nat) :
    ((words.drop 52).take 4 = ["ליתן", "לו", "מחנה", "שניה"]) ∧
    (s = secondCamp → s = 2) := by
  refine ⟨by decide, ?_⟩
  unfold secondCamp
  omega

theorem consequence (c : Nat) :
    ((words.drop 72).take 4 = ["תן", "לו", "מחנה", "שלישית"]) ∧
    (c = campsFromVerses → c = 3) := by
  refine ⟨by decide, ?_⟩
  unfold campsFromVerses
  omega

end Talmud.ThreeCampsFromThreeVerses

import VerifiedTalmud.Catalog
/-! 23a:1–3. Rabbi Yehoshua ben Korḥa has the mourners sit in silence, and Rabbi Ḥananya ben Gamliel is reported to have taught in the house of mourning. The model follows the weekly scale of the next paragraph. Each stage is one week; the fourth week follows three restricted weeks. -/
namespace Talmud.MournerFourWeeks
open Catalog

def paragraph1 : List String := ["וקורין", "שבעה", "ויוצאין", "רבי", "יהושע", "בן", "קרחה", "אומר", "לא", "שילכו", "ויטיילו", "בשוק", "אלא", "יושבין", "ודומין"]
def paragraph2 : List String := ["ואין", "אומרים", "שמועה", "ואגדה", "בבית", "האבל", "אמרו", "עליו", "על", "ר'", "חנניה", "בן", "גמליאל", "שהיה", "אומר", "שמועה", "ואגדה", "בבית", "האבל"]
def paragraph3 : List String := ["ת\"ר", "אבל", "שבת", "ראשונה", "אינו", "יוצא", "מפתח", "ביתו", "שניה", "יוצא", "ואינו", "יושב", "במקומו", "שלישית", "יושב", "במקומו", "ואינו", "מדבר", "רביעית", "הרי", "הוא", "ככל", "אדם"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev likeEveryone (week : Nat) : Bool := decide (4 ≤ week)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-korha» then decide ((words.drop 4).take 3 = ["יהושע", "בן", "קרחה"]) else
  if p = «rabbi-hanina-b-gamliel» then decide ((words.drop 25).take 3 = ["חנניה", "בן", "גמליאל"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rabbi-yehoshua-b-korha» = true ∧
     inPassage «rabbi-hanina-b-gamliel» = true ∧
     (words.drop 8).take 7 = ["לא", "שילכו", "ויטיילו", "בשוק", "אלא", "יושבין", "ודומין"] ∧
     (words.drop 28).take 6 = ["שהיה", "אומר", "שמועה", "ואגדה", "בבית", "האבל"]) ∧
    (likeEveryone 1 = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (a b c : Nat) :
    (inPassage «rabbi-yehoshua-b-korha» = true ∧
     inPassage «rabbi-hanina-b-gamliel» = true ∧
     (words.drop 36).take 2 = ["שבת", "ראשונה"] ∧
     (words.drop 42).take 1 = ["שניה"] ∧
     (words.drop 47).take 1 = ["שלישית"] ∧
     (words.drop 52).take 5 = ["רביעית", "הרי", "הוא", "ככל", "אדם"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c + 1 = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MournerFourWeeks

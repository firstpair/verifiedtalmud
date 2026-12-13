import VerifiedTalmud.Catalog
/-! 29a:13–14. Rav shortens each blessing while Shmuel gives a single combined text for the group replaced. With any common frame of unchanged blessings the counts agree only when the group has one member. The combined text includes the petitions mentioning David and the son of Jesse. In the count model, reducing the number of units by k means that exactly k plus one were replaced. This is independent of Abaye’s objection to the practice. -/
namespace Talmud.RavAndShmuelOnTheShortPrayer
open Catalog

def paragraph13 : List String := ["רבי", "יהושע", "אומר", "מעין", "שמנה", "עשרה:", "מאי", "מעין", "שמנה", "עשרה", "רב", "אמר", "מעין", "כל", "ברכה", "וברכה", "ושמואל", "אמר", "הביננו", "ה'", "אלהינו", "לדעת", "דרכיך", "ומול", "את", "לבבנו", "ליראתך", "ותסלח", "לנו", "להיות", "גאולים", "ורחקנו", "ממכאובינו", "ודשננו", "בנאות", "ארצך", "ונפוצותינו", "מארבע", "תקבץ", "והתועים", "על", "דעתך", "ישפטו", "ועל", "הרשעים", "תניף", "ידיך", "וישמחו", "צדיקים", "בבנין", "עירך", "ובתקון", "היכלך", "ובצמיחת", "קרן", "לדוד", "עבדך", "ובעריכת", "נר", "לבן", "ישי", "משיחך", "טרם", "נקרא", "אתה", "תענה", "ברוך", "אתה", "ה'", "שומע", "תפלה"]
def paragraph14 : List String := ["לייט", "עלה", "אביי", "אמאן", "דמצלי", "הביננו"]

def words : List String := paragraph13 ++ paragraph14
def perBlessing (fixed n : Nat) := fixed+n
def combined (fixed : Nat) := fixed+1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 0).take 2 = ["רבי", "יהושע"]) else
  if p = «rav» then decide ((words.drop 10).take 1 = ["רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 16).take 1 = ["ושמואל"]) else
  if p = «king-david» then decide ((words.drop 55).take 1 = ["לדוד"]) else
  if p = «jesse» then decide ((words.drop 60).take 1 = ["ישי"]) else
  if p = «abaye» then decide ((words.drop 73).take 1 = ["אביי"]) else
  false

theorem textualCase (f n : Nat) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «king-david» = true ∧
     inPassage «jesse» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 10).take 6 = ["רב", "אמר", "מעין", "כל", "ברכה", "וברכה"] ∧
     (words.drop 16).take 3 = ["ושמואל", "אמר", "הביננו"] ∧
     (words.drop 66).take 5 = ["ברוך", "אתה", "ה'", "שומע", "תפלה"]) ∧
    (perBlessing f n = combined f ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold perBlessing combined
  omega

theorem consequence (f n k : Nat) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «king-david» = true ∧
     inPassage «jesse» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 53).take 4 = ["ובצמיחת", "קרן", "לדוד", "עבדך"] ∧
     (words.drop 57).take 5 = ["ובעריכת", "נר", "לבן", "ישי", "משיחך"] ∧
     (words.drop 71).take 6 = ["לייט", "עלה", "אביי", "אמאן", "דמצלי", "הביננו"]) ∧
    (perBlessing f n = combined f + k ↔ n = k+1) := by
  refine ⟨by decide, ?_⟩
  unfold perBlessing combined
  omega

end Talmud.RavAndShmuelOnTheShortPrayer

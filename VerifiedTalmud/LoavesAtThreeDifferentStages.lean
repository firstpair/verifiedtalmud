import VerifiedTalmud.Catalog
/-! 46a:10–17. Before slaughter compare return with replacement. Between slaughter and sprinkling track fulfillment of the vow, where only impurity gains the frontlet’s effect. After sprinkling separation is from suitable bread. Include the broken-loaf case introduced in the preceding paragraph. The animal can be offered without bread in the thanks case. For the two lambs and loaves at 46b:1, the proposed bond from waving makes a single loss affect both sides. Compare the results without deciding whether waving creates the bond. -/
namespace Talmud.LoavesAtThreeDifferentStages
open Catalog

def paragraph10 : List String := ["נזרק", "הדם", "תורם", "מן", "השלם", "על", "הפרוס"]
def paragraph11 : List String := ["עד", "שלא", "שחטה", "יצא", "לחמה", "מכניסה", "ושוחט"]
def paragraph12 : List String := ["מששחטה", "יצא", "לחמה", "הדם", "יזרק", "והבשר", "יאכל", "וידי", "נדרו", "לא", "יצא", "והלחם", "פסול", "נזרק", "הדם", "תורם", "ממה", "שבפנים", "על", "שבחוץ"]
def paragraph13 : List String := ["עד", "שלא", "שחטה", "נטמא", "לחמה", "מביא", "לחם", "אחר", "ושוחט", "מששחטה", "נטמא", "לחמה", "הדם", "יזרק", "והבשר", "יאכל", "וידי", "נדרו", "יצא", "שהציץ", "מרצה", "על", "הטמא", "והלחם", "פסול"]
def paragraph14 : List String := ["נזרק", "הדם", "תורם", "מן", "הטהור", "על", "הטמא"]
def paragraph15 : List String := ["ואי", "ס\"ד", "שחיטה", "עושה", "זיקה", "כיון", "דהוזקקו", "זה", "לזה", "בשחיטה", "איפסיל", "ליה", "לחם", "תיפסל", "נמי", "תודה"]
def paragraph16 : List String := ["שאני", "תודה", "דרחמנא", "קרייה", "שלמים", "מה", "שלמים", "קרבים", "בלא", "לחם", "אף", "תודה", "קרבה", "בלא", "לחם"]
def paragraph17 : List String := ["א\"ר", "ירמיה", "אם", "תמצא", "לומר", "תנופה", "עושה", "זיקה", "אבד", "הלחם"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
def context46ap17 : List String := ["א\"ר", "ירמיה", "אם", "תמצא", "לומר", "תנופה", "עושה", "זיקה", "אבד", "הלחם"]
def context46ap9 : List String := ["מששחטה", "נפרס", "לחמה", "הדם", "יזרק", "והבשר", "יאכל", "וידי", "נדרו", "לא", "יצא", "והלחם", "פסול"]
def context46bp1 : List String := ["אבדו", "כבשים", "אבדו", "כבשים", "אבד", "הלחם"]
inductive Damage where
  | broken | outside | impure
  deriving DecidableEq
inductive Stage where
  | early | middle | late
  deriving DecidableEq
inductive Response where
  | replace | returnLoaf | invalid | credited | separate
  deriving DecidableEq
def action (d : Damage) : Stage → Response
  | .early => if d = .outside then .returnLoaf else .replace
  | .middle => if d = .impure then .credited else .invalid
  | .late => .separate
def lost (a b linked : Bool) := (a || (linked && b), b || (linked && a))
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((context46ap17.drop 0).take 2 = ["א\"ר", "ירמיה"]) else
  false

theorem textualCase (d : Damage) :
    ((words.drop 0).take 7 = ["נזרק", "הדם", "תורם", "מן", "השלם", "על", "הפרוס"] ∧
     (words.drop 10).take 4 = ["יצא", "לחמה", "מכניסה", "ושוחט"] ∧
     (words.drop 21).take 6 = ["וידי", "נדרו", "לא", "יצא", "והלחם", "פסול"] ∧
     (words.drop 29).take 5 = ["תורם", "ממה", "שבפנים", "על", "שבחוץ"] ∧
     (words.drop 37).take 6 = ["נטמא", "לחמה", "מביא", "לחם", "אחר", "ושוחט"] ∧
     (words.drop 50).take 7 = ["וידי", "נדרו", "יצא", "שהציץ", "מרצה", "על", "הטמא"] ∧
     (words.drop 61).take 5 = ["תורם", "מן", "הטהור", "על", "הטמא"]) ∧
    (((context46ap9.drop 0).take 11 = ["מששחטה", "נפרס", "לחמה", "הדם", "יזרק", "והבשר", "יאכל", "וידי", "נדרו", "לא", "יצא"]) ∧ ((action d .early = .returnLoaf ↔ d = .outside) ∧ (action d .middle = .credited ↔ d = .impure) ∧ action d .late = .separate)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 68).take 3 = ["שחיטה", "עושה", "זיקה"] ∧
     (words.drop 79).take 3 = ["תיפסל", "נמי", "תודה"] ∧
     (words.drop 82).take 5 = ["שאני", "תודה", "דרחמנא", "קרייה", "שלמים"] ∧
     (words.drop 92).take 5 = ["אף", "תודה", "קרבה", "בלא", "לחם"] ∧
     (words.drop 99).take 8 = ["אם", "תמצא", "לומר", "תנופה", "עושה", "זיקה", "אבד", "הלחם"]) ∧
    (((context46bp1.drop 0).take 6 = ["אבדו", "כבשים", "אבדו", "כבשים", "אבד", "הלחם"]) ∧ (lost a b true ≠ lost a b false ↔ a ≠ b)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.LoavesAtThreeDifferentStages

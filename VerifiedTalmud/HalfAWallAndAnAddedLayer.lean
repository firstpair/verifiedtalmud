import VerifiedTalmud.Catalog
import VerifiedTalmud.WheatBloodAndTheSharedWall
/-! 47b:1, 47b:15–16. With integral half-width and a wall no wider than eight cubits, the credited strip and further withdrawal total four cubits. The smooth-wall counterexample prompts a reading about annulment. For a base initially permissible, removal of the innovation suffices even when worked into the stone itself. -/
namespace Talmud.HalfAWallAndAnAddedLayer
open Catalog

def paragraph1 : List String := ["נידון", "מחצה", "על", "מחצה"]
def paragraph15 : List String := ["והא", "דומיא", "דבית", "תנן", "ובית", "לאו", "בגופיה", "הוא", "ומיתסר", "בית", "נמי", "איכא", "ביני", "אורבי"]
def paragraph16 : List String := ["מי", "לא", "עסקינן", "דשייע", "והדר", "שייעיה"]
def context47ap22 : List String := ["שלו", "ושל", "עבודת", "כוכבים"]
def context47ap21 : List String := ["מתני׳", "מי", "שהיה", "ביתו", "סמוך", "לעבודת", "כוכבים", "ונפל", "אסור", "לבנותו", "כיצד", "יעשה", "כונס", "בתוך", "שלו", "ארבע", "אמות", "ובונה"]
def context47bp17 : List String := ["אלא", "כי", "אתמר", "דרבי", "אמי", "לענין", "ביטול", "אתמר", "ואע\"ג", "דסייד", "וכייד", "בגופה", "של", "אבן", "כי", "נטל", "מה", "שחידש", "שפיר", "דמי"]
def context47bp13 : List String := ["מתני׳", "שלש", "אבנים", "הן", "אבן", "שחצבה", "מתחלה", "לבימוס", "הרי", "זו", "אסורה", "סיידה", "וכיידה", "לשם", "עבודת", "כוכבים", "נוטל", "מה", "שסייד", "וכייד", "ומותרת", "העמיד", "עליה", "עבודת", "כוכבים", "וסילקה", "הרי", "זו", "מותרת:"]
def words : List String := paragraph1 ++ paragraph15 ++ paragraph16

def outsideStrip (halfWidth : Nat) := WheatBloodAndTheSharedWall.required - halfWidth
def unrestricted (carvedForWorship layerPresent : Bool) := !carvedForWorship && !layerPresent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((context47bp17.drop 3).take 2 = ["דרבי", "אמי"]) else
  false

theorem allocation (w : Nat) :
    ((context47ap22.drop 0).take 4 = ["שלו", "ושל", "עבודת", "כוכבים"] ∧
     (context47ap21.drop 12).take 6 = ["כונס", "בתוך", "שלו", "ארבע", "אמות", "ובונה"] ∧
     (words.drop 0).take 4 = ["נידון", "מחצה", "על", "מחצה"]) ∧
    (w ≤ 4 → w + outsideStrip w = 4) := by
  refine ⟨by decide, ?_⟩
  unfold outsideStrip WheatBloodAndTheSharedWall.required
  omega

theorem layer (layer : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (context47bp17.drop 14).take 6 = ["כי", "נטל", "מה", "שחידש", "שפיר", "דמי"] ∧
     (context47bp13.drop 4).take 7 = ["אבן", "שחצבה", "מתחלה", "לבימוס", "הרי", "זו", "אסורה"] ∧
     (words.drop 8).take 5 = ["ובית", "לאו", "בגופיה", "הוא", "ומיתסר"] ∧
     (words.drop 21).take 3 = ["דשייע", "והדר", "שייעיה"]) ∧
    (unrestricted false layer = !layer ∧ unrestricted true layer = false) := by
  refine ⟨by decide, ?_⟩
  cases layer <;> decide

end Talmud.HalfAWallAndAnAddedLayer

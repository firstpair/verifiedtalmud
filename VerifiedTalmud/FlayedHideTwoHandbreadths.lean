import VerifiedTalmud.Catalog
/-! 123a:11–14. Read Rabbi Asi’s adjacent strip as a handle beyond the initial extra handbreadth only. Count whole extra handbreadths beyond the grip, starting at one. Abaye at 123a:15 distinguishes the single folded grip from the span laid out flat. Assume equal layers. -/
namespace Talmud.FlayedHideTwoHandbreadths
open Catalog

def paragraph11 : List String := ["תא", "שמע", "בעור", "שכנגד", "הבשר", "טמא", "עור", "שכנגד", "הבשר", "טמא", "הא", "בטפח", "הסמוך", "לבשר", "טהור", "תנא", "כל", "טפח", "הסמוך", "לבשר", "עור", "שכנגד", "הבשר", "קרי", "ליה"]
def paragraph12 : List String := ["ת\"ש", "המפשיט", "בבהמה", "ובחיה", "בטהורה", "ובטמאה", "בדקה", "ובגסה", "לשטיח", "כדי", "אחיזה", "וטפח", "הסמוך", "לבשר", "טהור"]
def paragraph13 : List String := ["הכא", "במאי", "עסקינן", "בטפח", "ראשון"]
def paragraph14 : List String := ["תנא", "כמה", "כדי", "אחיזה", "טפח", "והא", "תניא", "טפחיים"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
def context123ap9 : List String := ["אמר", "רב", "טהור", "המופשט", "רבי", "אסי", "אמר", "טפח", "הסמוך", "לבשר", "טמא"]
def context123ap15 : List String := ["אמר", "אביי", "טפח", "כפול", "תניא", "נמי", "הכי", "כמה", "כדי", "אחיזה", "טפח", "כפול"]
def stillHandle (adjacent : Bool) (extra : Nat) := adjacent && decide (1 < extra)
def spanBeforeFolding (grip : Nat) := 2 * grip
def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((context123ap9.drop 4).take 3 = ["רבי", "אסי", "אמר"]) else
  if p = «abaye» then decide ((context123ap15.drop 0).take 4 = ["אמר", "אביי", "טפח", "כפול"]) else
  false

theorem textualCase (k : Nat) (h : 0 < k) :
    (inPassage «rabbi-assi» = true ∧
     (words.drop 16).take 9 = ["כל", "טפח", "הסמוך", "לבשר", "עור", "שכנגד", "הבשר", "קרי", "ליה"] ∧
     (words.drop 36).take 4 = ["וטפח", "הסמוך", "לבשר", "טהור"] ∧
     (words.drop 43).take 2 = ["בטפח", "ראשון"]) ∧
    (stillHandle true k = false ↔ k = 1) := by
  refine ⟨by decide, ?_⟩
  simp [stillHandle]
  omega

theorem consequence (g : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 46).take 7 = ["כמה", "כדי", "אחיזה", "טפח", "והא", "תניא", "טפחיים"]) ∧
    (spanBeforeFolding g = 2 ↔ g = 1) := by
  refine ⟨by decide, ?_⟩
  unfold spanBeforeFolding
  omega

end Talmud.FlayedHideTwoHandbreadths

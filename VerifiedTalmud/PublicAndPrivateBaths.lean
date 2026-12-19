import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 11a:12. Use Rav Kahana’s reading. The first example would already settle a shared bath. Treat the second as extending the exemption to a private one. The objection would use the greater accumulation of dirt as a necessary condition. The answer makes the exemption invariant under this change of use. -/
namespace Talmud.PublicAndPrivateBaths
open Catalog

def words : List String := ["אי", "הכי", "היינו", "מרחץ", "אשמעינן", "מרחץ", "דרבים", "ואשמעינן", "מרחץ", "דיחיד", "דס\"ד", "אמינא", "מרחץ", "דרבים", "דנפיש", "זוהמיה", "אבל", "מרחץ", "דיחיד", "דלא", "נפיש", "זוהמיה", "אימא", "ליחייב", "במזוזה", "קמ\"ל"]

def context11ap11 : List String := ["רב", "כהנא", "מתרץ", "לטעמיה", "ביתך", "ביתך", "המיוחד", "לך", "פרט", "לבית", "התבן", "ולבית", "הבקר", "ולבית", "העצים", "ולבית", "האוצרות", "שפטורים", "מן", "המזוזה", "בסתם", "ויש", "שמחייבים", "בסתם", "באמת", "אמרו", "בית", "הכסא", "ובית", "הבורסקי", "ובית", "המרחץ", "ובית", "הטבילה", "ושהנשים", "נאותות", "בהן", "ומאי", "נאותות", "רוחצות", "פטורין", "מן", "המזוזה"]
def exempt (privateIncluded communal : Bool) := communal || privateIncluded
def inPassage (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((context11ap11.drop 0).take 4 = ["רב", "כהנא", "מתרץ", "לטעמיה"]) else
  false

theorem textualCase (communal : Bool) :
    (inPassage «rav-kahana-unspecified-bavli» = true ∧
     (words.drop 0).take 4 = ["אי", "הכי", "היינו", "מרחץ"] ∧
     (words.drop 5).take 5 = ["מרחץ", "דרבים", "ואשמעינן", "מרחץ", "דיחיד"]) ∧
    (((context11ap11.drop 37).take 6 = ["ומאי", "נאותות", "רוחצות", "פטורין", "מן", "המזוזה"]) ∧ (exempt false communal ≠ exempt true communal ↔ communal = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases communal <;> decide

theorem consequence (includePrivate : Bool) :
    (inPassage «rav-kahana-unspecified-bavli» = true ∧
     (words.drop 12).take 4 = ["מרחץ", "דרבים", "דנפיש", "זוהמיה"] ∧
     (words.drop 17).take 5 = ["מרחץ", "דיחיד", "דלא", "נפיש", "זוהמיה"] ∧
     (words.drop 22).take 4 = ["אימא", "ליחייב", "במזוזה", "קמ\"ל"]) ∧
    (((context11ap11.drop 37).take 6 = ["ומאי", "נאותות", "רוחצות", "פטורין", "מן", "המזוזה"]) ∧ (exempt includePrivate true = exempt includePrivate false ↔ includePrivate = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases includePrivate <;> decide

end Talmud.PublicAndPrivateBaths

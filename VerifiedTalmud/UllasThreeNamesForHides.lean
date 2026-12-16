import VerifiedTalmud.Catalog
/-! 22a:15. The Hebrew reads Hiyya bar Asi reporting Ulla. The aligned English reads Ami. The opening reference to Yehuda ben Beteira does not distinguish numbered namesakes. The conjunction attaches to the third term. Removing it gives the name diftera after matza and hifa. -/
namespace Talmud.UllasThreeNamesForHides
open Catalog

def words : List String := ["ר'", "יהודה", "בן", "בתירא", "אומר", "כו':", "א\"ר", "חייא", "בר", "אסי", "משמיה", "דעולא", "ג'", "עורות", "הן", "מצה", "חיפה", "ודיפתרא"]

abbrev hides117 := words.drop 15

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-asi» then decide ((words.drop 7).take 3 = ["חייא", "בר", "אסי"]) else
  if p = «ulla» then decide ((words.drop 11).take 1 = ["דעולא"]) else
  false

theorem textualCase  :
    (inPassage «rav-hiyya-b-asi» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 6).take 6 = ["א\"ר", "חייא", "בר", "אסי", "משמיה", "דעולא"] ∧
     (words.drop 12).take 3 = ["ג'", "עורות", "הן"]) ∧
    (hides117.length = 3 ∧ hides117.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-hiyya-b-asi» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 15).take 3 = ["מצה", "חיפה", "ודיפתרא"]) ∧
    (hides117.take 2 = ["מצה","חיפה"] ∧ hides117[2]!.toList.drop 1 = "דיפתרא".toList) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UllasThreeNamesForHides

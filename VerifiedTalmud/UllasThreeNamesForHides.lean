import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 22a:15. The opening cites Rabbi Yehuda ben Beteira. The Hebrew gives Ḥiyya bar Asi reporting Ulla’s classification, while the aligned English reads Ami. The conjunction attaches to the third term. Removing it gives the name diftera after matza and hifa. -/
namespace Talmud.UllasThreeNamesForHides
open Catalog

def words : List String := ["ר'", "יהודה", "בן", "בתירא", "אומר", "כו':", "א\"ר", "חייא", "בר", "אסי", "משמיה", "דעולא", "ג'", "עורות", "הן", "מצה", "חיפה", "ודיפתרא"]

abbrev hides117 := words.drop 15

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-asi» then decide ((words.drop 7).take 3 = ["חייא", "בר", "אסי"]) else
  if p = «ulla» then decide ((words.drop 11).take 1 = ["דעולא"]) else
  if p = «yehuda-ben-beteira-unspecified» then decide ((words.drop 0).take 4 = ["ר'", "יהודה", "בן", "בתירא"]) else
  false

theorem textualCase  :
    (inPassage «yehuda-ben-beteira-unspecified» = true ∧
     inPassage «rav-hiyya-b-asi» = true ∧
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

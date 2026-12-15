import VerifiedTalmud.Catalog
/-! 96b:11–12. The flags mark that the weavers of the Tabernacle curtains threw the shuttle and that it travelled four cubits. Liability is derived only if both hold. The flags mark that the shuttle passes through an exempt domain and that it lands in the domain of liability. Liability needs the second without the first; the narrow curtain is an exempt domain. -/
namespace Talmud.WeaversThrowingTheShuttle
open Catalog

def paragraph11 : List String := ["אלא", "אמר", "רב", "חסדא", "שכן", "אורג", "יריעות", "זורקין", "בוכיאר", "ביריעה", "והלא", "אוגדו", "בידו", "בניסכא", "בתרא"]
def paragraph12 : List String := ["והא", "במקום", "פטור", "קאזלא", "אלא", "שכן", "אורגי", "יריעות", "זורקין", "בוכיאר", "לשואליהן", "ודילמא", "גבי", "הדדי", "הוו", "יתבי", "מטו", "הדדי", "בחפת"]

def words : List String := paragraph11 ++ paragraph12
abbrev throwingDerived (weaversThrow fourCubits : Bool) : Bool := weaversThrow && fourCubits
abbrev liableForThrow (passesExemptDomain landsInDomain : Bool) : Bool := !passesExemptDomain && landsInDomain

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 2).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (w f : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 4).take 6 = ["שכן", "אורג", "יריעות", "זורקין", "בוכיאר", "ביריעה"]) ∧
    (throwingDerived w f = true ↔ w = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases f <;> decide

theorem consequence (p l : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 15).take 4 = ["והא", "במקום", "פטור", "קאזלא"]) ∧
    (liableForThrow p l = true ↔ p = false ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases l <;> decide

end Talmud.WeaversThrowingTheShuttle

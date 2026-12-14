import VerifiedTalmud.Catalog
/-! 46a:1–3. The flags mark a praising and a derogatory nickname. Destroying the idol is already commanded, so the phrase requires giving the place a derogatory name. “House of elevation” becomes “house of digging”, and “all-seeing eye” becomes “eye of a thorn”; a name neither praising nor derogatory does not suffice. -/
namespace Talmud.NicknamesForIdolatrousPlaces
open Catalog

def paragraph1 : List String := ["אמר", "לו", "ר\"ע", "והלא", "כבר", "נאמר", "(דברים", "יב,", "ב)", "אבד", "תאבדון", "אם", "כן", "מה", "ת\"ל", "ואבדתם", "את", "שמם", "מן", "המקום", "ההוא", "לכנות", "לה", "שם"]
def paragraph2 : List String := ["יכול", "לשבח", "לשבח", "ס\"ד", "אלא", "יכול", "לא", "לשבח", "ולא", "לגנאי", "ת\"ל", "(דברים", "ז,", "כו)", "שקץ", "תשקצנו", "ותעב", "תתעבנו", "כי", "חרם", "הוא"]
def paragraph3 : List String := ["הא", "כיצד", "היו", "קורין", "אותה", "בית", "גליא", "קורין", "אותה", "בית", "כריא", "עין", "כל", "עין", "קוץ"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev fitNickname (praising derogatory : Bool) : Bool := derogatory && !praising

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 2).take 1 = ["ר\"ע"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 21).take 3 = ["לכנות", "לה", "שם"]) ∧
    (fitNickname false true = true ∧ fitNickname true d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 52).take 4 = ["קורין", "אותה", "בית", "כריא"]) ∧
    (fitNickname false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NicknamesForIdolatrousPlaces

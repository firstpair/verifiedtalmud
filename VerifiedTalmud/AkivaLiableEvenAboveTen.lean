import VerifiedTalmud.Catalog
/-! 97a:13. The flags mark that the object crossed the public domain and that it passed above ten handbreadths. Rabbi Akiva holds him liable even above ten. Rabbi Elazar (ר״א, then ר׳ אלעזר) is the Amora Rabbi Elazar ben Pedat. The flags mark that the object passed in the public domain itself and that it passed above ten. They exempt even in the public domain itself, and all the more above ten. -/
namespace Talmud.AkivaLiableEvenAboveTen
open Catalog

def words : List String := ["ופליגא", "דר'", "אלעזר", "דאמר", "ר\"א", "מחייב", "היה", "ר'", "עקיבא", "אפילו", "למעלה", "מי'", "והאי", "דקתני", "רה\"ר", "עצמה", "להודיעך", "כחן", "דרבנן"]

abbrev akivaLiable (crossedPublic aboveTen : Bool) : Bool := crossedPublic
abbrev rabbisExempt (inPublicItself aboveTen : Bool) : Bool := inPublicItself || aboveTen

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 3).take 3 = ["דאמר", "ר\"א", "מחייב"]) else
  if p = «rabbi-akiva» then decide ((words.drop 5).take 4 = ["מחייב", "היה", "ר'", "עקיבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 5).take 7 = ["מחייב", "היה", "ר'", "עקיבא", "אפילו", "למעלה", "מי'"]) ∧
    (akivaLiable true a = true ∧ akivaLiable false true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 16).take 3 = ["להודיעך", "כחן", "דרבנן"]) ∧
    (rabbisExempt true false = true ∧ rabbisExempt false true = true ∧ rabbisExempt true t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.AkivaLiableEvenAboveTen

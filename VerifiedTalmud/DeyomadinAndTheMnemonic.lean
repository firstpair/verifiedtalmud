import VerifiedTalmud.Catalog
/-! 18a:12–13. Two posts joined as one corner. The mnemonic lists seven. -/
namespace Talmud.DeyomadinAndTheMnemonic
open Catalog

def paragraph12 : List String := ["מאי", "דיומדין", "א\"ר", "ירמיה", "בן", "אלעזר", "דיו", "עמודין:"]
def paragraph13 : List String := ["ד\"יו", "למ\"נודה", "שב\"ח", "זונ\"ית", "נתק\"לקל", "במי\"דה", "שלש\"ה", "סימן:"]

def words : List String := paragraph12 ++ paragraph13
abbrev posts2445 : Nat := 2
abbrev mnemonic2445 : List String := ["two","ostracized","praise","nourishment","ruin","measure","three"]

def inPassage (p : Person) : Bool :=
  if p = «rebbi-jeremiah-b-eleazar» then decide ((words.drop 2).take 4 = ["א\"ר", "ירמיה", "בן", "אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-jeremiah-b-eleazar» = true ∧
     (words.drop 0).take 8 = ["מאי", "דיומדין", "א\"ר", "ירמיה", "בן", "אלעזר", "דיו", "עמודין:"]) ∧
    (posts2445 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rebbi-jeremiah-b-eleazar» = true ∧
     (words.drop 8).take 8 = ["ד\"יו", "למ\"נודה", "שב\"ח", "זונ\"ית", "נתק\"לקל", "במי\"דה", "שלש\"ה", "סימן:"]) ∧
    (mnemonic2445.length = 7) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DeyomadinAndTheMnemonic

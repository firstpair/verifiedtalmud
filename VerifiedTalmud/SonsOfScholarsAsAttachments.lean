import VerifiedTalmud.Catalog
/-! 13b:10. Even at a wedding feast they are made attachments to the scholars. He is left unnamed: the catalog's entries for that name cannot yet be told apart. The first flag is that the father is alive; the second that he is present. Only in their fathers' lifetime and in their fathers' presence. -/
namespace Talmud.SonsOfScholarsAsAttachments
open Catalog

def words : List String := ["רבי", "אלעזר", "ב\"ר", "[צדוק]", "אומר", "אף", "בבית", "המשתה", "עושים", "אותם", "סניפים", "אמר", "רבא", "בחיי", "אביהם", "בפני", "אביהם"]

abbrev attached (fatherAlive fatherPresent : Bool) : Bool := fatherAlive && fatherPresent

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 11).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 5).take 6 = ["אף", "בבית", "המשתה", "עושים", "אותם", "סניפים"]) ∧
    (attached a true = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (p : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 13).take 4 = ["בחיי", "אביהם", "בפני", "אביהם"]) ∧
    (attached true p = p ∧ attached false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.SonsOfScholarsAsAttachments

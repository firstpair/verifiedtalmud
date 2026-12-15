import VerifiedTalmud.Catalog
/-! 19b:7. The first flag marks that an offering may come on Pesach, the second that it may come on a later festival: the two always agree. Rabbi Shimon of the baraita is taken to be Rabbi Shimon bar Yoḥai. The first flag marks an obligatory offering, the second a vow or gift offering. If the festival’s own offerings are set aside, vow and gift offerings certainly are. -/
namespace Talmud.WhateverComesOnPesachComesOnSukkot
open Catalog

def words : List String := ["ר\"ש", "אומר", "הרי", "הוא", "אומר", "בחג", "המצות", "ובחג", "השבועות", "ובחג", "הסוכות", "כל", "שבא", "בחג", "המצות", "בא", "בחג", "השבועות", "ובחג", "הסוכות", "וכל", "שלא", "בא", "בחג", "המצות", "אינו", "בא", "בחג", "השבועות", "ובחג", "הסוכות", "מתקיף", "לה", "ר'", "זירא", "השתא", "סלותי", "מסלתינן", "נדרים", "ונדבות", "מבעיא"]

abbrev sameAsPesach (pesach later : Bool) : Bool := pesach == later
abbrev voluntaryOnFestival (obligatory vowOffering : Bool) : Bool := obligatory && !vowOffering

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 1 = ["ר\"ש"]) else
  if p = «rav-zera» then decide ((words.drop 33).take 2 = ["ר'", "זירא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 11).take 9 = ["כל", "שבא", "בחג", "המצות", "בא", "בחג", "השבועות", "ובחג", "הסוכות"]) ∧
    (sameAsPesach p p = true ∧ sameAsPesach true false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (o : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 35).take 6 = ["השתא", "סלותי", "מסלתינן", "נדרים", "ונדבות", "מבעיא"]) ∧
    (voluntaryOnFestival true false = true ∧ voluntaryOnFestival o true = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.WhateverComesOnPesachComesOnSukkot

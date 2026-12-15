import VerifiedTalmud.Catalog
/-! 45b:10–11. The first flag marks sheep that come because of the two loaves, the second sheep that come for the day itself. Rabbi Akiva says they are different offerings. The flags mark offerings stated in Numbers and in Leviticus. Those of Numbers were offered in the wilderness; those of Leviticus, which accompany the loaves, were not. -/
namespace Talmud.SheepForThemselvesAndSheepForTheBread
open Catalog

def paragraph10 : List String := ["ר\"ע", "אומר", "יכול", "הן", "הן", "כבשים", "האמורים", "כאן", "הן", "הן", "כבשים", "האמורים", "בחומש", "הפקודים", "אמרת", "כשאתה", "מגיע", "אצל", "פרים", "ואילים", "אינן", "הן", "אלא", "הללו", "באין", "בגלל", "עצמן", "והללו", "באין", "בגלל", "לחם"]
def paragraph11 : List String := ["נמצא", "מה", "שאמור", "בחומש", "הפקודים", "קרב", "במדבר", "ומה", "שאמור", "בתורת", "כהנים", "לא", "קרב", "במדבר"]

def words : List String := paragraph10 ++ paragraph11
abbrev sameOffering (forBread forDay : Bool) : Bool := forBread == forDay
abbrev inWilderness (inNumbers inLeviticus : Bool) : Bool := inNumbers && !inLeviticus

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 2 = ["ר\"ע", "אומר"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 23).take 8 = ["הללו", "באין", "בגלל", "עצמן", "והללו", "באין", "בגלל", "לחם"]) ∧
    (sameOffering true false = false ∧ sameOffering b b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 32).take 6 = ["מה", "שאמור", "בחומש", "הפקודים", "קרב", "במדבר"]) ∧
    (inWilderness true false = true ∧ inWilderness n true = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.SheepForThemselvesAndSheepForTheBread

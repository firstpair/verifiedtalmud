import VerifiedTalmud.Catalog
/-! 11b:6–7. The first flag marks clothes the brothers themselves wear, the second the case of an eldest brother whose standing the others wish to uphold. Ulla in Rabbi Elazar’s name: what they wear is assessed, what their sons and daughters wear is not. The flags are as before. Rav Pappa says that sometimes even what they wear is not assessed: with the eldest brother, whose dignified dress the others want so that his words will be heeded. -/
namespace Talmud.ClothesOfBrothersWhoDivided
open Catalog

def paragraph6 : List String := ["ואמר", "עולא", "אמר", "ר'", "אלעזר", "האחין", "שחלקו", "מה", "שעליהן", "שמין", "ומה", "שעל", "בניהן", "ובנותיהן", "אין", "שמין"]
def paragraph7 : List String := ["אמר", "רב", "פפא", "פעמים", "אף", "מה", "שעליהן", "אין", "שמין", "משכחת", "לה", "בגדול", "אחי", "דניחא", "להו", "דלשתמעון", "מיליה"]

def words : List String := paragraph6 ++ paragraph7
abbrev assessed (onThemselves eldestDignity : Bool) : Bool := onThemselves && !eldestDignity

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 1).take 1 = ["עולא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 4).take 1 = ["אלעזר"]) else
  if p = «rav-pappa» then decide ((words.drop 17).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 7).take 9 = ["מה", "שעליהן", "שמין", "ומה", "שעל", "בניהן", "ובנותיהן", "אין", "שמין"]) ∧
    (assessed true false = true ∧ assessed false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (s : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 19).take 6 = ["פעמים", "אף", "מה", "שעליהן", "אין", "שמין"]) ∧
    (assessed s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ClothesOfBrothersWhoDivided

import VerifiedTalmud.Catalog
/-! 4a:3–5. The flags record that the trees are young saplings and that the plowing is before Rosh HaShana of the Sabbatical Year. The tradition permits young saplings; the verses forbid mature trees. The first flag selects Rabbi Yishmael, the second says the prohibition comes from the tradition rather than the verses. Rabbi Yishmael reads the verses as speaking of Shabbat, so for him the source is the tradition; for Rabbi Akiva it is the verses. Rabbi Akiva appears only in an abbreviation here. -/
namespace Talmud.HalakhaForYoungSaplings
open Catalog

def paragraph3 : List String := ["אלא", "אמר", "רב", "נחמן", "בר", "יצחק", "כי", "גמירי", "הלכתא", "למישרי", "ילדה", "קראי", "למיסר", "זקינה"]
def paragraph4 : List String := ["וכיון", "דהלכתא", "למשרי", "ילדה", "לאו", "ממילא", "זקינה", "אסירה"]
def paragraph5 : List String := ["אלא", "הלכתא", "לרבי", "ישמעאל", "קראי", "לר'", "עקיבא"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev plowAllowed (young beforeRoshHaShana : Bool) := young && beforeRoshHaShana
abbrev source (ishmaelView fromHalakha : Bool) := ishmaelView == fromHalakha

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 0).take 6 = ["אלא", "אמר", "רב", "נחמן", "בר", "יצחק"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 22).take 4 = ["אלא", "הלכתא", "לרבי", "ישמעאל"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 6).take 5 = ["כי", "גמירי", "הלכתא", "למישרי", "ילדה"]) ∧
    (plowAllowed y true = true ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (i h : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 22).take 5 = ["אלא", "הלכתא", "לרבי", "ישמעאל", "קראי"]) ∧
    (source i h = true ↔ (i = true ∧ h = true) ∨ (i = false ∧ h = false)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases h <;> decide

end Talmud.HalakhaForYoungSaplings

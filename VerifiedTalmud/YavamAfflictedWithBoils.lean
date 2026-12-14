import VerifiedTalmud.Catalog
/-! 4a:2–3. The flags record that the verses are juxtaposed and that a verse supports reading juxtapositions. The first flag records that the yavam is afflicted with boils; the second that the law is learned from the juxtaposition of the ox at threshing to levirate marriage. -/
namespace Talmud.YavamAfflictedWithBoils
open Catalog

def paragraph2 : List String := ["ואמר", "רבי", "אלעזר", "סמוכים", "מן", "התורה", "מנין", "שנאמר", "(תהלים", "קיא,", "ח)", "סמוכים", "לעד", "לעולם", "עשוים", "באמת", "וישר"]
def paragraph3 : List String := ["ואמר", "רב", "ששת", "אמר", "ר'", "אלעזר", "משום", "רבי", "אלעזר", "בן", "עזריה", "מנין", "ליבמה", "שנפלה", "לפני", "מוכה", "שחין", "שאין", "חוסמין", "אותה", "שנאמר", "(דברים", "כה,", "ד)", "לא", "תחסום", "שור", "בדישו", "וסמיך", "ליה", "כי", "ישבו", "אחים", "יחדיו"]

def words : List String := paragraph2 ++ paragraph3
abbrev learnable (juxtaposed verseSupport : Bool) := juxtaposed && verseSupport
abbrev notMuzzled (yavamHasBoils juxtaposition : Bool) := yavamHasBoils && juxtaposition

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 4 = ["ואמר", "רבי", "אלעזר", "סמוכים"]) else
  if p = «rav-sheshet» then decide ((words.drop 17).take 3 = ["ואמר", "רב", "ששת"]) else
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 23).take 5 = ["משום", "רבי", "אלעזר", "בן", "עזריה"]) else
  false

theorem textualCase (j s : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 11).take 6 = ["סמוכים", "לעד", "לעולם", "עשוים", "באמת", "וישר"]) ∧
    (learnable j s = true ↔ j = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases s <;> decide

theorem consequence (b j : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 41).take 10 = ["לא", "תחסום", "שור", "בדישו", "וסמיך", "ליה", "כי", "ישבו", "אחים", "יחדיו"]) ∧
    (notMuzzled b (learnable j true) = true ↔ b = true ∧ j = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases j <;> decide

end Talmud.YavamAfflictedWithBoils

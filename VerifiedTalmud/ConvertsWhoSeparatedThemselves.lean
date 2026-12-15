import VerifiedTalmud.Catalog
/-! 70a:2. The first flag marks a convert, the second one who separated himself from the impurity of the nations. Ezra 6:21 counts among those returning from Babylonia everyone who separated himself, which describes converts. The first flag marks a convert, the second an emancipated slave. The mishna lists both among those who came up from Babylonia; the verse is brought for them. -/
namespace Talmud.ConvertsWhoSeparatedThemselves
open Catalog

def words : List String := ["גירי", "וחרורי", "מנלן", "אמר", "רב", "חסדא", "דאמר", "קרא", "(עזרא", "ו,", "כא)", "וכל", "הנבדל", "מטומאת", "גויי", "הארץ", "אליהם"]

abbrev ascended (convert separated : Bool) : Bool := convert && separated
abbrev listedAsAscending (convert freed : Bool) : Bool := convert || freed

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 4).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 11).take 6 = ["וכל", "הנבדל", "מטומאת", "גויי", "הארץ", "אליהם"]) ∧
    (ascended true s = s ∧ ascended false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 0).take 3 = ["גירי", "וחרורי", "מנלן"]) ∧
    (listedAsAscending c true = true ∧ listedAsAscending false false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ConvertsWhoSeparatedThemselves

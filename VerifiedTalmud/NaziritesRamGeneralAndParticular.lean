import VerifiedTalmud.Catalog
/-! 4b:10–11. Topic 1 is a change of the offering’s type, 2 a change of its owner. Since the change of type already has a source, the verse is applied to the change of owner. Reading “he shall make” as a generalization and “offering” as a particularization covers only what the particular names, slaughter, and nothing else. -/
namespace Talmud.NaziritesRamGeneralAndParticular
open Catalog

def paragraph10 : List String := ["אלא", "אמר", "רב", "אשי", "אתיא", "מאיל", "נזיר", "דכתיב", "(במדבר", "ו,", "יז)", "ואת", "האיל", "יעשה", "זבח", "שלמים", "שתהא", "עשייתו", "לשם", "שלמים", "ואם", "אינו", "ענין", "לשינוי", "קודש", "דנפקא", "ליה", "מהתם", "תנהו", "ענין", "לשינוי", "בעלים"]
def paragraph11 : List String := ["אמר", "ליה", "רב", "אחא", "בר", "אבא", "לרבא", "אימא", "יעשה", "כלל", "זבח", "פרט", "כלל", "ופרט", "אין", "בכלל", "אלא", "מה", "שבפרט", "זביחה", "אין", "מידי", "אחרינא", "לא"]

def words : List String := paragraph10 ++ paragraph11
abbrev ramTeaches (sanctityHasSource ownerHasSource : Bool) : Nat := if !sanctityHasSource then 1 else if !ownerHasSource then 2 else 0
abbrev covered (generalThenParticular isSlaughter : Bool) : Bool := !generalThenParticular || isSlaughter

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 5 = ["אלא", "אמר", "רב", "אשי", "אתיא"]) else
  if p = «rav-aha-b-abba» then decide ((words.drop 32).take 7 = ["אמר", "ליה", "רב", "אחא", "בר", "אבא", "לרבא"]) else
  if p = «rava» then decide ((words.drop 36).take 3 = ["בר", "אבא", "לרבא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-aha-b-abba» = true ∧
     inPassage «rava» = true ∧
     (words.drop 20).take 12 = ["ואם", "אינו", "ענין", "לשינוי", "קודש", "דנפקא", "ליה", "מהתם", "תנהו", "ענין", "לשינוי", "בעלים"]) ∧
    (ramTeaches true false = 2 ∧ ramTeaches false o = 1) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-aha-b-abba» = true ∧
     inPassage «rava» = true ∧
     (words.drop 39).take 5 = ["אימא", "יעשה", "כלל", "זבח", "פרט"]) ∧
    (covered true false = false ∧ covered true true = true ∧ covered false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.NaziritesRamGeneralAndParticular

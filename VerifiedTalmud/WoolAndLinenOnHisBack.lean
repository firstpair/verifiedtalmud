import VerifiedTalmud.Catalog
/-! 55b:5–6. The first flag marks a vow against wool, the second covering with raw fleece. He may cover himself with fleece, which is not “wool” in common speech. The first flag marks a vow made because of the smell of a load, the second carrying it on his back. Rabbi Yehuda judges by the vower’s intent: he may cover himself but may not carry it on his back. Rabbi Yehuda of the Mishnah is taken to be Rabbi Yehuda bar Ilai. -/
namespace Talmud.WoolAndLinenOnHisBack
open Catalog

def paragraph5 : List String := ["מתני׳", "הנודר", "מן", "הכסות", "מותר", "בשק", "וביריעה", "ובחמילה", "אמר", "קונם", "צמר", "עולה", "עלי", "מותר", "להתכסות", "בגיזי", "צמר", "הפשתן", "עולה", "עלי", "מותר", "להתכסות", "באניצי", "פשתן"]
def paragraph6 : List String := ["ר'", "יהודה", "אומר", "הכל", "לפי", "הנודר", "טען", "והזיע", "והיה", "ריחו", "קשה", "אמר", "קונם", "צמר", "ופשתים", "עולה", "עלי", "מותר", "להתכסות", "ואסור", "להפשיל", "לאחוריו:"]

def words : List String := paragraph5 ++ paragraph6
abbrev mayCoverWith (vowedWool fleece : Bool) : Bool := !vowedWool || fleece
abbrev mayCarry (smellVow onBack : Bool) : Bool := !(smellVow && onBack)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 25).take 3 = ["יהודה", "אומר", "הכל"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 7 = ["צמר", "עולה", "עלי", "מותר", "להתכסות", "בגיזי", "צמר"]) ∧
    (mayCoverWith true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 41).take 4 = ["מותר", "להתכסות", "ואסור", "להפשיל"]) ∧
    (mayCarry true b = !b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.WoolAndLinenOnHisBack

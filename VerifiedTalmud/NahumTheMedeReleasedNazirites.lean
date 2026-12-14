import VerifiedTalmud.Catalog
/-! 32b:1–2. The first flag marks that the question asked about knowledge of the destruction and the second that they would still have vowed. They answered that they would not have vowed, and he released them. The first flag marks a vow taken before the Temple was destroyed and the second Naḥum’s release. The Sages hold the earlier vows binding whatever he ruled. -/
namespace Talmud.NahumTheMedeReleasedNazirites
open Catalog

def paragraph1 : List String := ["ואם", "משנגנבה", "בהמתו", "נזר", "אינו", "נזיר", "וזו", "טעות", "טעה", "נחום", "המדי", "כשעלו", "נזירים", "מן", "הגולה", "ומצאו", "בהמ\"ק", "חרב", "אמר", "להם", "נחום", "המדי", "אילו", "הייתם", "יודעין", "שבהמ\"ק", "חרב", "הייתם", "נוזרים", "אמרו", "לו", "לא", "והתירן", "נחום", "המדי"]
def paragraph2 : List String := ["וכשבא", "הדבר", "אצל", "חכמים", "אמרו", "כל", "שנזר", "עד", "שלא", "חרב", "בהמ\"ק", "נזיר", "ומשחרב", "בהמ\"ק", "אינו", "נזיר:"]

def words : List String := paragraph1 ++ paragraph2
abbrev nahumReleases (knewDestroyed wouldVow : Bool) := knewDestroyed && !wouldVow
abbrev bindsAfterRuling (vowedBeforeDestruction nahumReleased : Bool) := vowedBeforeDestruction

def inPassage (p : Person) : Bool :=
  if p = «nahum-hamedi» then decide ((words.drop 9).take 2 = ["נחום", "המדי"]) else
  false

theorem textualCase (k w : Bool) :
    (inPassage «nahum-hamedi» = true ∧
     (words.drop 32).take 3 = ["והתירן", "נחום", "המדי"]) ∧
    (nahumReleases k w = true ↔ k = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases w <;> decide

theorem consequence (v r : Bool) :
    (inPassage «nahum-hamedi» = true ∧
     (words.drop 35).take 10 = ["וכשבא", "הדבר", "אצל", "חכמים", "אמרו", "כל", "שנזר", "עד", "שלא", "חרב"]) ∧
    (bindsAfterRuling true r = true ∧ (bindsAfterRuling v true = true ↔ v = true)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases r <;> decide

end Talmud.NahumTheMedeReleasedNazirites

import VerifiedTalmud.Catalog
/-! 57a:18–19. The flags record that the dreamer lets blood and that this happens in a dream. Rav Naḥman bar Yitzḥak appears only in an abbreviation and is not modeled. The first flag says the sins are enumerated, the second that they are enumerated in order to be forgiven. Read so, the two teachings agree. -/
namespace Talmud.BloodLettingInADream
open Catalog

def paragraph18 : List String := ["תני", "תנא", "קמיה", "דר\"נ", "בר", "יצחק", "המקיז", "דם", "בחלום", "עונותיו", "מחולין", "לו"]
def paragraph19 : List String := ["והתניא", "עונותיו", "סדורין", "לו", "מאי", "סדורין", "סדורין", "לימחל"]

def words : List String := paragraph18 ++ paragraph19
abbrev forgiven (letsBlood inDream : Bool) := letsBlood && inDream
abbrev consistent (enumerated forgivenLater : Bool) := !enumerated || forgivenLater

theorem textualCase (b d : Bool) :
    ((words.drop 6).take 6 = ["המקיז", "דם", "בחלום", "עונותיו", "מחולין", "לו"]) ∧
    (forgiven b d = true ↔ b = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases d <;> decide

theorem consequence (f : Bool) :
    ((words.drop 18).take 2 = ["סדורין", "לימחל"]) ∧
    (consistent true f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.BloodLettingInADream

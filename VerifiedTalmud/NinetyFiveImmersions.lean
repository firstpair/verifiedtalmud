import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 30a:1–2. Sixty-six days of purity less a week leave fifty-nine, and thirty-five more are added. She came at twilight, so one more immersion is required. -/
namespace Talmud.NinetyFiveImmersions
open Catalog

def paragraph1 : List String := ["מכדי", "ימי", "טהרה", "כמה", "הוו", "שתין", "ושיתא", "דל", "שבוע", "ג'", "דאטבלינן", "לה", "פשו", "להו", "שתין", "נכי", "חדא", "שתין", "נכי", "חדא", "ותלתין", "וה'", "תשעין", "וד'", "הויין", "תשעין", "וחמש", "מאי", "עבידתייהו"]
def paragraph2 : List String := ["אמר", "רב", "ירמיה", "מדפתי", "כגון", "שבאת", "לפנינו", "בין", "השמשות", "דיהבינן", "לה", "טבילה", "יתירתא"]

def words : List String := paragraph1 ++ paragraph2


def inPassage (p : Person) : Bool :=
  if p = «rav-yirmeyah-of-difti» then decide ((words.drop 30).take 3 = ["רב", "ירמיה", "מדפתי"]) else
  false

theorem textualCase (p : Nat) :
    (inPassage «rav-yirmeyah-of-difti» = true ∧
     (words.drop 1).take 6 = ["ימי", "טהרה", "כמה", "הוו", "שתין", "ושיתא"] ∧
     (words.drop 12).take 5 = ["פשו", "להו", "שתין", "נכי", "חדא"]) ∧
    (p = 66 → p - 7 = 59 ∧ p - 7 + 35 = 94) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n : Nat) :
    (inPassage «rav-yirmeyah-of-difti» = true ∧
     (words.drop 38).take 4 = ["דיהבינן", "לה", "טבילה", "יתירתא"]) ∧
    (n = 94 → n + 1 = 95) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.NinetyFiveImmersions

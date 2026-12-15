import VerifiedTalmud.Catalog
/-! 34a:1–2. The flags mark that one witness testifies and that he admits he snatched it. He would swear against one witness, but having admitted snatching he is like a robber and cannot. The flags mark that he is liable to take an oath and that he is able to swear. One liable to an oath who cannot swear pays. Rabbi Abba is the Amora. -/
namespace Talmud.LiableToSwearButCannotPays
open Catalog

def paragraph1 : List String := ["היכי", "נידיינוה", "דייני", "להאי", "דינא", "לישלם", "ליכא", "תרי", "סהדי", "ליפטריה", "איכא", "חד", "סהדא", "לישתבע", "הא", "אמר", "מיחטף", "חטפה", "וכיון", "דאמר", "דחטפה", "הוה", "ליה", "כגזלן"]
def paragraph2 : List String := ["אמר", "(להו)", "רבי", "אבא", "הוי", "מחויב", "שבועה", "שאינו", "יכול", "לישבע", "וכל", "המחויב", "שבועה", "שאינו", "יכול", "לישבע", "משלם"]

def words : List String := paragraph1 ++ paragraph2
abbrev mayTakeOath (oneWitness admitsSnatching : Bool) : Bool := oneWitness && !admitsSnatching
abbrev pays (obligatedOath canSwear : Bool) : Bool := obligatedOath && !canSwear

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 26).take 2 = ["רבי", "אבא"]) else
  false

theorem textualCase (o a : Bool) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 14).take 4 = ["הא", "אמר", "מיחטף", "חטפה"]) ∧
    (mayTakeOath o a = true ↔ o = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases a <;> decide

theorem consequence (l c : Bool) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 34).take 7 = ["וכל", "המחויב", "שבועה", "שאינו", "יכול", "לישבע", "משלם"]) ∧
    (pays l c = true ↔ l = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases c <;> decide

end Talmud.LiableToSwearButCannotPays

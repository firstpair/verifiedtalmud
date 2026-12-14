import VerifiedTalmud.Catalog
/-! 79b:9–10. Amounts are in any common unit. Rabbi Meir requires an olive-bulk, Rabbi Yehuda an egg-bulk; an amount between the two counts for Rabbi Meir only. If an egg-bulk satisfies, it also settles the mind, so the date that settles the mind must be smaller than the egg; then any amount of an egg-bulk or more exceeds it. -/
namespace Talmud.ZimmunOliveOrEggBulk
open Catalog

def paragraph9 : List String := ["אלא", "מהכא", "עד", "כמה", "מזמנין", "עד", "כזית", "דברי", "ר'", "מאיר", "רבי", "יהודה", "אומר", "עד", "כביצה", "במאי", "קא", "מיפלגי", "ר'", "מאיר", "סבר", "ואכלת", "זו", "אכילה", "ושבעת", "זו", "שתיה", "ואכילה", "בכזית", "ור'", "יהודה", "סבר", "(דברים", "ח,", "י)", "ואכלת", "ושבעת", "אכילה", "שיש", "בה", "שביעה", "ואי", "זה", "זה", "כביצה"]
def paragraph10 : List String := ["ואי", "ס\"ד", "כותבת", "הגסה", "שאמרו", "יתירה", "מכביצה", "השתא", "כביצה", "שבועי", "משבעא", "דעתא", "לא", "מיתבא", "אלא", "לאו", "שמע", "מינה", "כותבת", "הגסה", "שאמרו", "פחות", "מכביצה", "כביצה", "משבעא", "ככותבת", "מיתבא", "דעתיה"]

def words : List String := paragraph9 ++ paragraph10
abbrev meirQ (eaten olive : Nat) : Prop := olive ≤ eaten
abbrev yehudaQ (eaten egg : Nat) : Prop := egg ≤ eaten
abbrev coherent (date egg : Nat) : Prop := date < egg

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 7).take 3 = ["דברי", "ר'", "מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 10).take 4 = ["רבי", "יהודה", "אומר", "עד"]) else
  false

theorem textualCase (o x e : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 2).take 5 = ["עד", "כמה", "מזמנין", "עד", "כזית"]) ∧
    (o ≤ x → x < e → meirQ x o ∧ ¬ yehudaQ x e) := by
  refine ⟨by decide, ?_⟩
  unfold meirQ yehudaQ
  omega

theorem consequence (d e x : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 63).take 5 = ["כותבת", "הגסה", "שאמרו", "פחות", "מכביצה"]) ∧
    (coherent d e → e ≤ x → d ≤ x) := by
  refine ⟨by decide, ?_⟩
  unfold coherent
  omega

end Talmud.ZimmunOliveOrEggBulk

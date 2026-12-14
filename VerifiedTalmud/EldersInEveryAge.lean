import VerifiedTalmud.Catalog
/-! 28b:7–8. Count Abraham, Isaac and Jacob once each. The list records only the persons named individually in these two paragraphs, not the elders of Egypt and the wilderness. -/
namespace Talmud.EldersInEveryAge
open Catalog

def paragraph7 : List String := ["היו", "במצרים", "ישיבה", "עמהם", "שנאמר", "(שמות", "ג,", "טז)", "לך", "ואספת", "את", "זקני", "ישראל", "היו", "במדבר", "ישיבה", "עמהם", "שנאמר", "(במדבר", "יא,", "טז)", "אספה", "לי", "שבעים", "איש", "מזקני", "ישראל", "אברהם", "אבינו", "זקן", "ויושב", "בישיבה", "היה", "שנאמר", "(בראשית", "כד,", "א)", "ואברהם", "זקן", "בא", "בימים", "יצחק", "אבינו", "זקן", "ויושב", "בישיבה", "היה", "שנאמר", "(בראשית", "כז,", "א)", "ויהי", "כי", "זקן", "יצחק", "יעקב", "אבינו", "זקן", "ויושב", "בישיבה", "היה", "שנאמר", "(בראשית", "מח,", "י)", "ועיני", "ישראל", "כבדו", "מזוקן"]
def paragraph8 : List String := ["אליעזר", "עבד", "אברהם", "זקן", "ויושב", "בישיבה", "היה", "שנאמר", "(בראשית", "כד,", "ב)", "ויאמר", "אברהם", "אל", "עבדו", "זקן", "ביתו", "המושל", "בכל", "אשר", "לו", "אר\"א", "שמושל", "בתורת", "רבו", "(בראשית", "טו,", "ב)", "הוא", "דמשק", "אליעזר", "א\"ר", "אלעזר", "שדולה", "ומשקה", "מתורתו", "של", "רבו", "לאחרים"]

def words : List String := paragraph7 ++ paragraph8
abbrev elder (p : Person) : Bool := p = «abraham» || p = «isaac» || p = «jacob» || p = «eliezer»

def inPassage (p : Person) : Bool :=
  if p = «abraham» then decide ((words.drop 27).take 2 = ["אברהם", "אבינו"]) else
  if p = «isaac» then decide ((words.drop 41).take 2 = ["יצחק", "אבינו"]) else
  if p = «jacob» then decide ((words.drop 55).take 2 = ["יעקב", "אבינו"]) else
  if p = «eliezer» then decide ((words.drop 69).take 3 = ["אליעזר", "עבד", "אברהם"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     inPassage «jacob» = true ∧
     inPassage «eliezer» = true ∧
     (words.drop 27).take 6 = ["אברהם", "אבינו", "זקן", "ויושב", "בישיבה", "היה"] ∧
     (words.drop 41).take 6 = ["יצחק", "אבינו", "זקן", "ויושב", "בישיבה", "היה"] ∧
     (words.drop 55).take 6 = ["יעקב", "אבינו", "זקן", "ויושב", "בישיבה", "היה"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     inPassage «jacob» = true ∧
     inPassage «eliezer» = true ∧
     (words.drop 69).take 7 = ["אליעזר", "עבד", "אברהם", "זקן", "ויושב", "בישיבה", "היה"]) ∧
    (elder «abraham» = true ∧ elder «isaac» = true ∧ elder «jacob» = true ∧ elder «eliezer» = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EldersInEveryAge

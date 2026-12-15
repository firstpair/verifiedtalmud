import VerifiedTalmud.Catalog
/-! 137b:6–7. Roles: 0 the circumciser (“concerning circumcision”), 1 the father (“to bring him into the covenant of Abraham our father”), 2 those standing (“as he entered the covenant…”). Each gets its own formula. Role 3 is the one who recites the additional blessing (המברך); the circumciser (0), father (1) and those standing (2) say other formulas. -/
namespace Talmud.CovenantOfAbrahamOurFather
open Catalog

def paragraph6 : List String := ["מל", "ולא", "פרע:", "ת\"ר", "המל", "אומר", "אקב\"ו", "על", "המילה", "אבי", "הבן", "אומר", "אקב\"ו", "להכניסו", "בבריתו", "של", "אברהם", "אבינו", "העומדים", "אומרים", "כשם", "שנכנס", "לברית", "כך", "יכנס", "לתורה", "לחופה", "ולמע\"ט"]
def paragraph7 : List String := ["והמברך", "אומר", "אשר", "קידש", "ידיד", "מבטן", "חוק", "בשארו", "שם", "וצאצאיו", "חתם", "באות", "ברית", "קדש", "על", "כן", "בשכר", "זאת", "אל", "חי", "חלקנו", "צוה", "להציל", "ידידות", "שארינו", "משחת", "למען", "בריתו", "אשר", "שם", "בבשרנו", "בא\"י", "כורת", "הברית"]

def words : List String := paragraph6 ++ paragraph7
abbrev blessingBy (role : Nat) : Nat := if role = 0 then 1 else if role = 1 then 2 else 3
abbrev saysAdditional (role : Nat) : Bool := decide (role = 3)

def inPassage (p : Person) : Bool :=
  if p = «abraham» then decide ((words.drop 16).take 1 = ["אברהם"]) else
  false

theorem textualCase  :
    (inPassage «abraham» = true ∧
     (words.drop 13).take 5 = ["להכניסו", "בבריתו", "של", "אברהם", "אבינו"]) ∧
    (blessingBy 0 = 1 ∧ blessingBy 1 = 2 ∧ blessingBy 2 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abraham» = true ∧
     (words.drop 30).take 4 = ["אשר", "קידש", "ידיד", "מבטן"]) ∧
    (saysAdditional 3 = true ∧ saysAdditional 0 = false ∧ saysAdditional 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CovenantOfAbrahamOurFather

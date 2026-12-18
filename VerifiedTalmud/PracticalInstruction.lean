import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 88a:15–17. Model the grounds in dispute, holding all other conditions fixed. Akavya serves as a test case. The two positions differ on the source of authority, and Elazar explicitly invokes lack of practical instruction. -/
namespace Talmud.PracticalInstruction
open Catalog

def narrow (own received acted : Prop) := acted ∧ ¬own ∧ received
def broad (speaker : Person) (acted : Prop) := speaker = «rabbi-elazar-b-pedat» ∧ acted
def exampleCase (elder : Person) (acted : Prop) := elder = «akavyah-b-mahalalel» ∧ ¬acted
def attribution15 : List String := ["ג'", "בתי", "דינין", "וכו':", "אמר", "רב", "כהנא", "הוא", "אומר", "מפי", "השמועה", "והן", "אומרין", "מפי", "השמועה", "אינו", "נהרג"]

def participant (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((attribution15.drop 5).take 2 = ["רב", "כהנא"]) else
  false

theorem includes (o r a : Prop) (h : narrow o r a) : (participant «rav-kahana-unspecified-bavli» = true) ∧
    (broad «rabbi-elazar-b-pedat» a) := by
  refine ⟨by decide, ?_⟩
  exact ⟨rfl,h.1⟩
theorem separates (o r a : Prop) : (participant «rav-kahana-unspecified-bavli» = true) ∧
    ((broad «rabbi-elazar-b-pedat» a ∧ ¬narrow o r a) ↔ (a ∧ (o ∨ ¬r))) := by
  refine ⟨by decide, ?_⟩
  classical
  simp [broad,narrow]; intro ha; by_cases ho : o <;> simp [ha,ho]
theorem witness (a : Prop) (h : exampleCase «akavyah-b-mahalalel» a) (o r : Prop) :
    ¬narrow o r a ∧ ¬broad «rabbi-elazar-b-pedat» a :=
  ⟨fun x => h.2 x.1, fun x => h.2 x.2⟩

end Talmud.PracticalInstruction

import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! Sotah 13a:7–8. SOURCE: the interpretation of Kiriath Arba through four
pairs. MODEL: the list is ordered as in the passage. Capacity of eight is
a separate hypothesis for testing an additional claim. -/
namespace Talmud.FourCouples
open Catalog

def couples : List (Person × Person) :=
  [(«adam»,«eve»),(«abraham»,«sarah»),(«isaac»,«rebecca»),(«jacob»,«leah»)]
def occupants := couples.flatMap fun x => [x.1,x.2]

def attribution7 : List String := ["(מאילו", "מאילו)", "כיון", "שהגיעו", "למערת", "המכפלה", "אתא", "עשו", "קא", "מעכב", "אמר", "להן", "(בראשית", "לה,", "כז)", "ממרא", "קרית", "הארבע", "היא", "חברון", "ואמר", "רבי", "יצחק", "קרית", "ארבע", "ארבע", "זוגות", "היו", "אדם", "וחוה", "אברהם", "ושרה", "יצחק", "ורבקה", "יעקב", "ולאה", "איהו", "קברה", "ללאה", "בדידיה", "והאי", "דפייש", "דידי", "הוא"]
def attribution8 : List String := ["אמרו", "ליה", "זבינתה", "אמר", "להו", "נהי", "דזביני", "בכירותא", "פשיטותא", "מי", "זביני", "אמרו", "ליה", "אין", "דכתיב", "(בראשית", "נ,", "ה)", "בקברי", "אשר", "כריתי", "לי", "וא\"ר", "יוחנן", "משום", "ר\"ש", "בן", "יהוצדק", "אין", "כירה", "אלא", "לשון", "מכירה", "שכן", "בכרכי", "הים", "קורין", "למכירה", "כירה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((attribution7.drop 21).take 2 = ["רבי", "יצחק"]) else
  if p = «adam» then decide ((attribution7.drop 28).take 1 = ["אדם"]) else
  if p = «eve» then decide ((attribution7.drop 29).take 1 = ["וחוה"]) else
  if p = «abraham» then decide ((attribution7.drop 30).take 1 = ["אברהם"]) else
  if p = «sarah» then decide ((attribution7.drop 31).take 1 = ["ושרה"]) else
  if p = «isaac» then decide ((attribution7.drop 32).take 1 = ["יצחק"]) else
  if p = «rebecca» then decide ((attribution7.drop 33).take 1 = ["ורבקה"]) else
  if p = «jacob» then decide ((attribution7.drop 34).take 1 = ["יעקב"]) else
  if p = «leah» then decide ((attribution7.drop 35).take 1 = ["ולאה"]) else
  if p = «esau» then decide ((attribution7.drop 7).take 1 = ["עשו"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution8.drop 23).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-yehotsadak» then decide ((attribution8.drop 25).take 3 = ["ר\"ש", "בן", "יהוצדק"]) else
  false

theorem distinct : (participant «rabbi-yitzhak» = true ∧
     participant «adam» = true ∧
     participant «eve» = true ∧
     participant «abraham» = true ∧
     participant «sarah» = true ∧
     participant «isaac» = true ∧
     participant «rebecca» = true ∧
     participant «jacob» = true ∧
     participant «leah» = true ∧
     participant «esau» = true) ∧
    (occupants.Nodup ∧ occupants.length = 8) := by
  refine ⟨by decide, ?_⟩
  decide

theorem lastPair (p : Person) : (participant «rabbi-yitzhak» = true ∧
     participant «adam» = true ∧
     participant «eve» = true ∧
     participant «abraham» = true ∧
     participant «sarah» = true ∧
     participant «isaac» = true ∧
     participant «rebecca» = true ∧
     participant «jacob» = true ∧
     participant «leah» = true ∧
     participant «esau» = true) ∧
    ((«jacob»,p) ∈ couples ↔ p = «leah») := by
  refine ⟨by decide, ?_⟩
  have a : «jacob» ≠ «adam» := by decide
  have b : «jacob» ≠ «abraham» := by decide
  have c : «jacob» ≠ «isaac» := by decide
  simp [couples,a,b,c]

theorem outsideList : (participant «rabbi-yitzhak» = true ∧
     participant «adam» = true ∧
     participant «eve» = true ∧
     participant «abraham» = true ∧
     participant «sarah» = true ∧
     participant «isaac» = true ∧
     participant «rebecca» = true ∧
     participant «jacob» = true ∧
     participant «leah» = true ∧
     participant «esau» = true) ∧
    («esau» ∉ occupants ∧ «jacob» ∈ occupants) := by
  refine ⟨by decide, ?_⟩
  decide

theorem addClaim (p : Person) (h : p ∉ occupants) :
    (participant «rabbi-yitzhak» = true ∧
     participant «adam» = true ∧
     participant «eve» = true ∧
     participant «abraham» = true ∧
     participant «sarah» = true ∧
     participant «isaac» = true ∧
     participant «rebecca» = true ∧
     participant «jacob» = true ∧
     participant «leah» = true ∧
     participant «esau» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-shimon-b-yehotsadak» = true) ∧
    ((p :: occupants).Nodup ∧ 8 < (p :: occupants).length) := by
  refine ⟨by decide, ?_⟩
  exact ⟨List.nodup_cons.mpr ⟨h,distinct.2.1⟩, by simp [distinct.2.2]⟩

theorem limit : (participant «rabbi-yitzhak» = true ∧
     participant «adam» = true ∧
     participant «eve» = true ∧
     participant «abraham» = true ∧
     participant «sarah» = true ∧
     participant «isaac» = true ∧
     participant «rebecca» = true ∧
     participant «jacob» = true ∧
     participant «leah» = true ∧
     participant «esau» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-shimon-b-yehotsadak» = true) ∧
    ((«esau» :: occupants).Nodup ∧ 8 < («esau» :: occupants).length) := by
  refine ⟨by decide, ?_⟩
  exact (addClaim _ outsideList.2.1).2

end Talmud.FourCouples

import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 59a:4–9. OBJECTION Model the years of leadership by a nonempty pair of periods. A peer in the first period suffices to defeat an all-years claim. -/
namespace Talmud.AllYears
open Catalog

def rivals : List (Person × Person) :=
  [(«king-saul»,«samuel-(prophet)»), («king-david»,«ira-the-jairite»), («king-solomon»,«shimei»), («hezekiah»,«shevna»), («ezra»,«nehemiah»)]
def uniqueThroughout (hasPeer : Person → Person → Bool → Prop) (p : Person) :=
  ∀ year q, hasPeer p q year → q = p

def attribution4 : List String := ["ואמר", "רבה", "בריה", "דרבא", "ואיתימא", "רבי", "הילל", "בריה", "דרבי", "וולס", "מימות", "משה", "ועד", "רבי", "לא", "מצינו", "תורה", "וגדולה", "במקום", "אחד"]
def attribution5 : List String := ["ולא", "הא", "הוה", "יהושע", "הוה", "אלעזר", "הא", "הוה", "אלעזר", "הוה", "פנחס", "והא", "הוה", "פנחס", "הוו", "זקנים"]
def attribution9 : List String := ["אמר", "רב", "אחא", "בריה", "דרבא", "אף", "אני", "אומר", "מימות", "רבי", "ועד", "רב", "אשי", "לא", "מצינו", "תורה", "וגדולה", "במקום", "אחד", "ולא", "והא", "הוה", "הונא", "בר", "נתן", "שאני", "הונא", "בר", "נתן", "דמיכף", "הוה", "כייף", "ליה", "לרב", "אשי:"]

def participant (p : Person) : Bool :=
  if p = «rabba-son-of-rava» then decide ((attribution4.drop 1).take 3 = ["רבה", "בריה", "דרבא"]) else
  if p = «rabbi-hillel-b-rabbi-valles» then decide ((attribution4.drop 5).take 5 = ["רבי", "הילל", "בריה", "דרבי", "וולס"]) else
  if p = «joshua» then decide ((attribution5.drop 3).take 1 = ["יהושע"]) else
  if p = «elazar» then decide ((attribution5.drop 3).take 3 = ["יהושע", "הוה", "אלעזר"]) else
  if p = «pinchas» then decide ((attribution5.drop 8).take 3 = ["אלעזר", "הוה", "פנחס"]) else
  if p = «rav-aha-b-rava» then decide ((attribution9.drop 1).take 4 = ["רב", "אחא", "בריה", "דרבא"]) else
  if p = «rav-huna-b-rav-natan» then decide ((attribution9.drop 26).take 4 = ["הונא", "בר", "נתן", "דמיכף"]) else
  false

theorem earlierCounts (peer : Person → Person → Bool → Prop)
    (h : ∀ pair ∈ rivals, peer pair.1 pair.2 false) :
    (peer «king-saul» «samuel-(prophet)» false ∧
     peer «king-david» «ira-the-jairite» false ∧
     peer «king-solomon» «shimei» false ∧
     peer «hezekiah» «shevna» false ∧
     peer «ezra» «nehemiah» false) ∧
    (¬ uniqueThroughout peer «king-saul» ∧ ¬ uniqueThroughout peer «king-david» ∧
    ¬ uniqueThroughout peer «king-solomon» ∧ ¬ uniqueThroughout peer «hezekiah» ∧
    ¬ uniqueThroughout peer «ezra») := by
  refine ⟨⟨h («king-saul»,«samuel-(prophet)») (by decide), h («king-david»,«ira-the-jairite») (by decide), h («king-solomon»,«shimei») (by decide), h («hezekiah»,«shevna») (by decide), h («ezra»,«nehemiah») (by decide)⟩, ?_⟩
  have exclude (a b : Person) (m : (a,b) ∈ rivals) (d : b ≠ a) :
      ¬ uniqueThroughout peer a := fun k => d (k false b (h (a,b) m))
  exact ⟨exclude _ «samuel-(prophet)» (by decide) (by decide), exclude _ «ira-the-jairite» (by decide) (by decide),
    exclude _ «shimei» (by decide) (by decide), exclude _ «shevna» (by decide) (by decide),
    exclude _ «nehemiah» (by decide) (by decide)⟩

theorem distinguish :
    (rivals.map Prod.snd).Nodup ∧
    [«samuel-(prophet)»,«ira-the-jairite»,«shimei»,«shevna»,«nehemiah»] = rivals.map Prod.snd := by decide

def spans : List (Person × Person) := [(«moses»,«rabi»), («rabi»,«rav-ashi»)]

theorem commonEndpoint (p : Person) :
    (participant «rabba-son-of-rava» = true ∧
     participant «rabbi-hillel-b-rabbi-valles» = true ∧
     participant «joshua» = true ∧
     participant «elazar» = true ∧
     participant «pinchas» = true ∧
     participant «rav-aha-b-rava» = true ∧
     participant «rav-huna-b-rav-natan» = true) ∧
    (((«moses»,p) ∈ spans ∧ (p,«rav-ashi») ∈ spans) ↔ p = «rabi») := by
  refine ⟨by decide, ?_⟩
  simp [spans, show «moses» ≠ «rabi» by decide, show «rav-ashi» ≠ «rabi» by decide]

end Talmud.AllYears

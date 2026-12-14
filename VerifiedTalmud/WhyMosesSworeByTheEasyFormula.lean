import VerifiedTalmud.Catalog
/-! 25a:11–14. The first flag says the oath says “all the mitzvot”, the second that it specifies further. Unspecified, it could mean the fringes, which equal all the mitzvot. The flags say the oath names idolatry and the whole Torah. Only with both is it complete; Moses took a phrase that was not burdensome instead. -/
namespace Talmud.WhyMosesSworeByTheEasyFormula
open Catalog

def paragraph11 : List String := ["ולשבע", "יתהון", "דמקיימיתון", "כל", "מצוות", "משמע", "מצוַת", "ציצית", "דאמר", "מר", "שקולה", "מצוַת", "ציצית", "כנגד", "כל", "מצוות", "שבתורה"]
def paragraph12 : List String := ["ולשבע", "יתהון", "דמקיימיתון", "תורה", "משמע", "תורה", "אחת", "ולשבע", "יתהון", "דמקיימיתון", "תורות", "משמע", "תורת", "מנחה", "תורת", "חטאת", "תורת", "אשם", "ולשבע", "יתהון", "דמקיימיתון", "[תורות]", "ומצוות", "[תורות]", "משמע", "תורת", "המנחה", "מצוות", "משמע", "מצות", "המלך"]
def paragraph13 : List String := ["ולשבע", "יתהון", "דמקיימיתון", "תורה", "כולה", "תורה", "כולה", "משמע", "עבודת", "כוכבים", "דתניא", "חמורה", "עבודת", "כוכבים", "שכל", "הכופר", "בה", "כאילו", "מודה", "בתורה", "כולה"]
def paragraph14 : List String := ["ולשבע", "יתהון", "דמקיימיתון", "עבודת", "כוכבים", "ותורה", "כולה", "אי", "נמי", "שש", "מאות", "ושלוש", "עשרה", "מצוות", "אלא", "משה", "רבינו", "מילתא", "דלא", "טריחא", "נקט:"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev ambiguous (saysAll specified : Bool) := saysAll && !specified
abbrev oathCovers (idolatry wholeTorah : Bool) := idolatry && wholeTorah

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 83).take 3 = ["אלא", "משה", "רבינו"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 2).take 6 = ["דמקיימיתון", "כל", "מצוות", "משמע", "מצוַת", "ציצית"]) ∧
    (ambiguous true s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (i w : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 69).take 7 = ["ולשבע", "יתהון", "דמקיימיתון", "עבודת", "כוכבים", "ותורה", "כולה"]) ∧
    (oathCovers i w = true ↔ i = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases w <;> decide

end Talmud.WhyMosesSworeByTheEasyFormula

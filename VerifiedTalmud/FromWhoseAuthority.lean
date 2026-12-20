import VerifiedTalmud.Catalog
/-! 43b:9, 43b:10. Rabbi Yosei son of Rabbi Ḥanina explains Rabbi Yoḥanan’s distinction against the background of Reish Lakish’s comparison. Under the Rabbis’ view the father can receive in either case, while the young woman’s position varies with the direction of the change. It also removes the daughter from paternal authority, yet the cited clause allows her own participation. The corrected account considers consent, with the later qualification using a view on which consent to levirate betrothal is unnecessary. -/
namespace Talmud.FromWhoseAuthority
open Catalog

def paragraph9 : List String := ["ואמר", "ר'", "יוסי", "בר'", "חנינא", "מאי", "טעמיה", "דר'", "יוחנן", "אליבא", "דרבנן", "גירושין", "דמכנסת", "עצמה", "לרשות", "אביה", "בין", "היא", "ובין", "אביה", "קידושין", "דמפקעת", "עצמה", "מרשות", "אביה", "אביה", "ולא", "היא"]
def paragraph10 : List String := ["והרי", "מאמר", "דמפקעת", "עצמה", "מרשות", "אביה", "ותנן"]
def context43bp8 : List String := ["אמר", "ר\"ל", "כמחלוקת", "לגירושין", "כך", "מחלוקת", "לקידושין", "ורבי", "יוחנן", "אמר", "מחלוקת", "לגירושין", "אבל", "לקידושין", "דברי", "הכל", "אביה", "ולא", "היא"]
def context44ap1 : List String := ["קטנה", "מן", "האירוסין", "אין", "עושים", "בה", "מאמר", "אלא", "מדעת", "אביה", "והנערה", "בין", "מדעת", "עצמה", "בין", "מדעת", "אביה", "(מה", "שאין", "כן", "בקידושין)"]
def context44ap2 : List String := ["אלא", "אי", "איתמר", "הכי", "איתמר", "אמר", "רבי", "יוסי", "בר'", "חנינא", "מאי", "טעמיה", "דר'", "יוחנן", "אליבא", "דרבנן", "קידושין", "דמדעתה", "אביה", "ולא", "היא", "גירושין", "דבעל", "כרחה", "בין", "היא", "בין", "אביה"]
def context44ap3 : List String := ["הרי", "מאמר", "דמדעתה", "וקתני", "בין", "היא", "ובין", "אביה", "התם", "במאמר", "דבעל", "כרחה", "ורבי", "היא", "דתניא", "העושה", "מאמר", "ביבמתו", "שלא", "מדעתה", "רבי", "אומר", "קנה", "וחכ\"א", "לא", "קנה"]
def words : List String := paragraph9 ++ paragraph10

def receives (father returns : Bool) := father || returns
def byConsent (father required : Bool) := father || !required

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 2).take 3 = ["יוסי", "בר'", "חנינא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 2 = ["יוחנן", "אליבא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context43bp8.drop 0).take 2 = ["אמר", "ר\"ל"]) else
  false

theorem firstAccount (f : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 11).take 9 = ["גירושין", "דמכנסת", "עצמה", "לרשות", "אביה", "בין", "היא", "ובין", "אביה"] ∧
     (words.drop 20).take 8 = ["קידושין", "דמפקעת", "עצמה", "מרשות", "אביה", "אביה", "ולא", "היא"]) ∧
    (receives f true ≠ receives f false ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem counterexample (f : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context44ap1.drop 10).take 7 = ["והנערה", "בין", "מדעת", "עצמה", "בין", "מדעת", "אביה"] ∧
     (context44ap2.drop 16).take 5 = ["קידושין", "דמדעתה", "אביה", "ולא", "היא"] ∧
     (context44ap3.drop 8).take 4 = ["התם", "במאמר", "דבעל", "כרחה"] ∧
     (words.drop 28).take 7 = ["והרי", "מאמר", "דמפקעת", "עצמה", "מרשות", "אביה", "ותנן"]) ∧
    (receives f false ≠ byConsent f false ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FromWhoseAuthority

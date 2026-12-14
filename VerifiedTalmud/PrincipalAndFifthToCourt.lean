import VerifiedTalmud.Catalog
/-! 103b:6–7. Take the added fifth as a quarter of the principal, so that it is a fifth of the total. Rabbi Elazar son of Rabbi Tzadok is left unnamed because of namesakes. The second flag marks a robber who knows whom he robbed. -/
namespace Talmud.PrincipalAndFifthToCourt
open Catalog

def paragraph6 : List String := ["ורבי", "טרפון", "אע\"ג", "דאישתבע", "עבוד", "רבנן", "תקנתא", "דתניא", "ר'", "אלעזר", "ברבי", "צדוק", "אומר", "תקנה", "גדולה", "התקינו", "שאם", "היתה", "הוצאה", "יתירה", "על", "הקרן", "משלם", "קרן", "וחומש", "לבית", "דין", "ומביא", "אשמו", "ומתכפר", "לו"]
def paragraph7 : List String := ["ור'", "עקיבא", "כי", "עבוד", "רבנן", "תקנתא", "היכא", "דידע", "למאן", "גזליה", "דקא", "מהדר", "ליה", "ממונא", "למריה", "גזל", "אחד", "מחמשה", "דלא", "ידע", "למאן", "גזליה", "דלא", "הדר", "ממונא", "למריה", "לא", "עבוד", "רבנן", "תקנתא"]

def words : List String := paragraph6 ++ paragraph7
abbrev remedy (akiva knowsVictim : Bool) := !akiva || knowsVictim

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 0).take 2 = ["ורבי", "טרפון"]) else
  if p = «rabbi-akiva» then decide ((words.drop 32).take 2 = ["עקיבא", "כי"]) else
  false

theorem textualCase (principal fifth paid : Nat) :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 22).take 9 = ["משלם", "קרן", "וחומש", "לבית", "דין", "ומביא", "אשמו", "ומתכפר", "לו"]) ∧
    (fifth * 4 = principal → paid = principal + fifth → paid * 4 = principal * 5) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (k : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 37).take 4 = ["היכא", "דידע", "למאן", "גזליה"] ∧
     (words.drop 49).take 4 = ["דלא", "ידע", "למאן", "גזליה"]) ∧
    (remedy true k = true ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.PrincipalAndFifthToCourt

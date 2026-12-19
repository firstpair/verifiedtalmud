import VerifiedTalmud.Catalog
/-! 21a:15. This is the baraita raised against Shmuel. The opening clause continues on 21b:1. Under its plain reading consent of the obligated party is necessary for both sin and guilt offerings. Before the later reconciliation, compare the first clause to the burnt and peace offerings at 21b:2. The latter appear to succeed without consent despite Shmuel’s statement about the burnt offering. -/
namespace Talmud.ConsentWhenAnotherPays
open Catalog

def words : List String := ["מיתיבי", "חטאתו", "ואשמו", "של", "פלוני", "עלי"]

def context21ap13 : List String := ["אמר", "שמואל", "עולה", "צריכה", "דעת", "שנאמר", "לרצונו", "מאי", "קמ\"ל", "תנינא", "אף", "על", "פי", "שאין", "מתכפר", "לו", "עד", "שיתרצה", "שנאמר", "לרצונו"]
def context21bp1 : List String := ["לדעת", "יצא", "שלא", "לדעת", "לא", "יצא"]
def context21bp2 : List String := ["עולתו", "ושלמיו", "של", "פלוני", "עלי", "בין", "לדעת", "בין", "שלא", "לדעת", "יצא"]
inductive Kind where
  | sin | guilt | burnt | peace
  deriving DecidableEq
def baraita (k : Kind) (consent : Bool) :=
  match k with
  | .sin | .guilt => consent
  | .burnt | .peace => true
def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((context21ap13.drop 0).take 5 = ["אמר", "שמואל", "עולה", "צריכה", "דעת"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 1).take 5 = ["חטאתו", "ואשמו", "של", "פלוני", "עלי"]) ∧
    (((context21bp1.drop 0).take 6 = ["לדעת", "יצא", "שלא", "לדעת", "לא", "יצא"] ∧ (context21bp2.drop 0).take 11 = ["עולתו", "ושלמיו", "של", "פלוני", "עלי", "בין", "לדעת", "בין", "שלא", "לדעת", "יצא"]) ∧ (baraita .sin c = c ∧ baraita .guilt c = c)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (k : Kind) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 1 = ["מיתיבי"] ∧
     (words.drop 3).take 3 = ["של", "פלוני", "עלי"]) ∧
    (((context21bp1.drop 0).take 6 = ["לדעת", "יצא", "שלא", "לדעת", "לא", "יצא"] ∧ (context21bp2.drop 0).take 11 = ["עולתו", "ושלמיו", "של", "פלוני", "עלי", "בין", "לדעת", "בין", "שלא", "לדעת", "יצא"]) ∧ (baraita k false = true ↔ k = .burnt ∨ k = .peace)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.ConsentWhenAnotherPays

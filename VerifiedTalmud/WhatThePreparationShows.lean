import VerifiedTalmud.Catalog
/-! 2b:3, 2b:4. Encode the two contrasts as visibly different preparations. Apply Rabbi Shimon’s credit on the reading that treats the spoken words as describing the implement or preparation. Rav Ashi distinguishes a designation of the offering itself. Treat ordinary slaughter, sprinkling and collection as common to the compared offerings. Under the proposed account the benefit of a revealing act arises exactly when the designation would otherwise defeat credit. -/
namespace Talmud.WhatThePreparationShows
open Catalog

def paragraph3 : List String := ["שאין", "המנחות", "דומות", "לזבחים", "שהקומץ", "מחבת", "לשום", "מרחשת", "מעשיה", "מוכיחין", "עליה", "לשום", "מחבת", "חריבה", "לשום", "בלולה", "מעשיה", "מוכיחין", "עליה", "לשום", "חריבה"]
def paragraph4 : List String := ["אבל", "בזבחים", "אינו", "כן", "שחיטה", "אחת", "לכולן", "וזריקה", "אחת", "לכולן", "וקבלה", "אחת", "לכולן"]
def context2bp2 : List String := ["לימא", "מתני'", "דלא", "כר'", "שמעון", "דתניא", "ר'", "שמעון", "אומר", "כל", "המנחות", "שנקמצו", "שלא", "לשמן", "כשירות", "ועלו", "לבעלים", "לשם", "חובה"]
def context2bp5 : List String := ["הניחא", "לרב", "אשי", "דאמר", "כאן", "בקומץ", "מחבת", "לשום", "מרחשת", "כאן", "בקומץ", "מנחת", "מחבת", "לשום", "מנחת", "מרחשת"]
def words : List String := paragraph3 ++ paragraph4

inductive Preparation where
  | pan | deepPan | dry | mixed
  deriving DecidableEq
def sign (actual spoken : Preparation) := actual != spoken
def recognized (different visible : Bool) := different && visible
def outcome (wrong visible : Bool) := !wrong || recognized wrong visible

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context2bp2.drop 7).take 2 = ["שמעון", "אומר"]) else
  if p = «rav-ashi» then decide ((context2bp5.drop 1).take 2 = ["לרב", "אשי"]) else
  false

theorem visibleDifference :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-ashi» = true ∧
     (context2bp2.drop 14).take 5 = ["כשירות", "ועלו", "לבעלים", "לשם", "חובה"] ∧
     (context2bp5.drop 9).take 7 = ["כאן", "בקומץ", "מנחת", "מחבת", "לשום", "מנחת", "מרחשת"] ∧
     (words.drop 4).take 9 = ["שהקומץ", "מחבת", "לשום", "מרחשת", "מעשיה", "מוכיחין", "עליה", "לשום", "מחבת"] ∧
     (words.drop 13).take 8 = ["חריבה", "לשום", "בלולה", "מעשיה", "מוכיחין", "עליה", "לשום", "חריבה"]) ∧
    (sign .pan .deepPan = true ∧ sign .dry .mixed = true ∧ outcome true (sign .dry .mixed) = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem uniformRites (w : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (context2bp2.drop 14).take 5 = ["כשירות", "ועלו", "לבעלים", "לשם", "חובה"] ∧
     (words.drop 25).take 9 = ["שחיטה", "אחת", "לכולן", "וזריקה", "אחת", "לכולן", "וקבלה", "אחת", "לכולן"]) ∧
    (outcome w false ≠ outcome w true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WhatThePreparationShows

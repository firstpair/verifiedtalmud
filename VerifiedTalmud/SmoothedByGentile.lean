import VerifiedTalmud.Catalog
/-! 11b:1–3. Tithes. Not your grain. -/
namespace Talmud.SmoothedByGentile
open Catalog

def paragraph1 : List String := ["ממורחין", "מן", "העובד", "כוכבים", "מעשרן", "והן", "שלו"]
def paragraph2 : List String := ["דמרחינהו", "מאן", "אילימא", "דמרחינהו", "עובד", "כוכבים", "דגנך", "אמר", "רחמנא", "ולא", "דגן", "עובד", "כוכבים"]
def paragraph3 : List String := ["אלא", "דמרחינהו", "ישראל", "מרשות", "עובד", "כוכבים", "מעשרן", "דאין", "קנין", "לעובד", "כוכבים", "בארץ", "ישראל", "להפקיע", "מיד", "מעשר", "והן", "שלו", "דאמר", "ליה", "קאתינא", "מכח", "גברא", "דלא", "מצית", "אישתעיה", "דינא", "בהדיה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev tithe5576 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 7 = ["ממורחין", "מן", "העובד", "כוכבים", "מעשרן", "והן", "שלו"]) ∧
    (tithe5576 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 7 = ["דגנך", "אמר", "רחמנא", "ולא", "דגן", "עובד", "כוכבים"]) ∧
    (tithe5576 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SmoothedByGentile

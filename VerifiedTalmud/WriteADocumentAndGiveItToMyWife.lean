import VerifiedTalmud.Catalog
/-! 65b:9–10. The first flag says the words express divorce, the second that they are said to the agents. “Write a bill of divorce and give it to my wife” counts: they write and give it. “Release her”, “sustain her”, “treat her according to the law” or “appropriately” do not express divorce, so he said nothing. -/
namespace Talmud.WriteADocumentAndGiveItToMyWife
open Catalog

def paragraph9 : List String := ["מתני׳", "האומר", "כתבו", "גט", "ותנו", "לאשתי", "גרשוה", "כתבו", "איגרת", "ותנו", "לה", "הרי", "אלו", "יכתבו", "ויתנו"]
def paragraph10 : List String := ["פטרוה", "פרנסוה", "עשו", "לה", "כנימוס", "עשו", "לה", "כראוי", "לא", "אמר", "כלום:"]

def words : List String := paragraph9 ++ paragraph10
abbrev effective (expressesDivorce saidToAgents : Bool) : Bool := expressesDivorce && saidToAgents

theorem textualCase (a : Bool) :
    ((words.drop 2).take 4 = ["כתבו", "גט", "ותנו", "לאשתי"]) ∧
    (effective true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    ((words.drop 15).take 11 = ["פטרוה", "פרנסוה", "עשו", "לה", "כנימוס", "עשו", "לה", "כראוי", "לא", "אמר", "כלום:"]) ∧
    (effective false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.WriteADocumentAndGiveItToMyWife

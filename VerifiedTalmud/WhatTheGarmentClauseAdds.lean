import VerifiedTalmud.Catalog
/-! 43a:22. Rabbi Shimon’s discussion includes a blind person’s garment because others can see it. Test when that criterion changes a wearer-only reading. The question then asks how the Rabbis use the same inclusion. The Rabbis use the phrase in comparing three and five corners. Formalize containment of four as a minimum. Against an exact-four test, the first additional case is five. -/
namespace Talmud.WhatTheGarmentClauseAdds
open Catalog

def words : List String := ["ורבנן"]
def context43ap19 : List String := ["ר\"ש", "פוטר", "בנשים", "מאי", "טעמא", "דר\"ש", "דתניא", "(במדבר", "טו,", "לט)", "וראיתם", "אותו", "פרט", "לכסות", "לילה"]
def context43ap20 : List String := ["אתה", "אומר", "פרט", "לכסות", "לילה", "או", "אינו", "אלא", "פרט", "לכסות", "סומא", "כשהוא", "אומר", "(דברים", "כב,", "יב)", "אשר", "תכסה", "בה", "הרי", "כסות", "סומא", "אמור", "הא", "מה", "אני", "מקיים", "וראיתם", "אותו", "פרט", "לכסות", "לילה"]
def context43ap21 : List String := ["ומה", "ראית", "לרבות", "כסות", "סומא", "ולהוציא", "כסות", "לילה", "מרבה", "אני", "כסות", "סומא", "שישנה", "בראיה", "אצל", "אחרים", "ומוציא", "אני", "כסות", "לילה", "שאינה", "בראיה", "אצל", "אחרים"]
def context43bp1 : List String := ["האי", "אשר", "תכסה", "בה", "מאי", "עבדי", "ליה", "מיבעי", "להו", "לכדתניא", "(דברים", "כב,", "יב)", "על", "ארבע", "כנפות", "כסותך", "ארבע", "ולא", "שלש"]
def context43bp2 : List String := ["אתה", "אומר", "ארבע", "ולא", "שלש", "או", "אינו", "אלא", "ארבע", "ולא", "חמש", "כשהוא", "אומר", "אשר", "תכסה", "בה", "הרי", "בעלת", "חמש", "אמור", "ומה", "אני", "מקיים", "על", "ארבע", "ארבע", "ולא", "שלש"]
def context43bp3 : List String := ["ומה", "ראית", "לרבות", "בעלת", "חמש", "ולהוציא", "בעלת", "שלש", "מרבה", "אני", "בעלת", "חמש", "שיש", "בכלל", "חמש", "ארבע", "ומוציא", "אני", "בעלת", "שלש", "שאין", "בכלל", "שלש", "ארבע"]


def seen (owner others : Bool) := owner || others
def corners (n : Nat) := 4 ≤ n

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context43ap19.drop 0).take 3 = ["ר\"ש", "פוטר", "בנשים"]) else
  false

theorem unassignedText (a b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (context43ap20.drop 16).take 7 = ["אשר", "תכסה", "בה", "הרי", "כסות", "סומא", "אמור"] ∧
     (context43ap21.drop 10).take 6 = ["כסות", "סומא", "שישנה", "בראיה", "אצל", "אחרים"] ∧
     (words.drop 0).take 1 = ["ורבנן"]) ∧
    (seen a b ≠ a ↔ a = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem cornersRule (n : Nat) :
    ((context43bp1.drop 0).take 7 = ["האי", "אשר", "תכסה", "בה", "מאי", "עבדי", "ליה"] ∧
     (context43bp2.drop 16).take 4 = ["הרי", "בעלת", "חמש", "אמור"] ∧
     (context43bp3.drop 12).take 4 = ["שיש", "בכלל", "חמש", "ארבע"] ∧
     (words.drop 0).take 1 = ["ורבנן"]) ∧
    ((corners n ∧ n ≠ 4) ↔ 5 ≤ n) := by
  refine ⟨by decide, ?_⟩
  unfold corners
  omega

end Talmud.WhatTheGarmentClauseAdds

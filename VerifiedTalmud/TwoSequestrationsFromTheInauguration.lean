import VerifiedTalmud.Catalog
/-! 3b:10–11. The mishnayot sequester the priest seven days before Yom Kippur and seven days before the burning of the red heifer, two cases of seven days each, though Rabbi Yoḥanan was said to teach only one. The first flag marks the red heifer, the second Yom Kippur. Rabbi Minyomi bar Ḥilkiya in the name of Rabbi Maḥseya bar Idi, and Ravin, cite Rabbi Yoḥanan (in Rabbi Yishmael’s name): “to do” is the heifer, “to atone” is Yom Kippur, so the verse yields both only when both are read in it. Rav Minyomi bar Ḥilkiya is the catalog entry; the Hebrew gives him the title Rabbi. -/
namespace Talmud.TwoSequestrationsFromTheInauguration
open Catalog

def paragraph10 : List String := ["ר'", "יוחנן", "מתני", "חדא", "והא", "אנן", "תנן", "שבעת", "ימים", "קודם", "יום", "הכפורים", "ושבעת", "ימים", "קודם", "שריפת", "הפרה", "מעלה", "בעלמא"]
def paragraph11 : List String := ["והא", "א\"ר", "מניומי", "בר", "חלקיה", "א\"ר", "מחסיא", "בר", "אידי", "א\"ר", "יוחנן", "כאשר", "עשה", "ביום", "הזה", "צוה", "ה'", "לעשות", "לכפר", "עליכם", "לעשות", "אלו", "מעשה", "פרה", "לכפר", "אלו", "מעשה", "יום", "הכפורים", "ההוא", "דרביה", "דכי", "אתא", "רבין", "אמר", "רבי", "יוחנן", "משום", "רבי", "ישמעאל", "לעשות", "אלו", "מעשה", "פרה", "לכפר", "אלו", "מעשה", "יום", "הכפורים"]

def words : List String := paragraph10 ++ paragraph11
abbrev days (cases perCase : Nat) : Nat := cases * perCase
abbrev derived (heifer dayOfAtonement : Bool) : Bool := heifer && dayOfAtonement

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 54).take 2 = ["רבי", "יוחנן"]) else
  if p = «rav-minyomi-b-hilkiya» then decide ((words.drop 21).take 3 = ["מניומי", "בר", "חלקיה"]) else
  if p = «ravin» then decide ((words.drop 52).take 1 = ["רבין"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 57).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-minyomi-b-hilkiya» = true ∧
     inPassage «ravin» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 7).take 10 = ["שבעת", "ימים", "קודם", "יום", "הכפורים", "ושבעת", "ימים", "קודם", "שריפת", "הפרה"]) ∧
    (n = 2 → days n 7 = 14) := by
  refine ⟨by decide, ?_⟩
  unfold days
  omega

theorem consequence (y : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-minyomi-b-hilkiya» = true ∧
     inPassage «ravin» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 39).take 9 = ["לעשות", "אלו", "מעשה", "פרה", "לכפר", "אלו", "מעשה", "יום", "הכפורים"]) ∧
    (derived true y = y) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.TwoSequestrationsFromTheInauguration

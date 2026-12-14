import VerifiedTalmud.Catalog
/-! 12b:14–16. The first flag marks a passage with a theme of the Shema, the second that reciting it would burden the congregation. The passage of Balak has the theme, but its length is a burden. The Exodus alone would also make the passages on interest and on weights candidates. Balak has, besides, the verse about lying down and rising, matching the Shema’s “when you lie down and when you rise up”. -/
namespace Talmud.BalaksPassageInTheShema
open Catalog

def paragraph14 : List String := ["אמר", "ר'", "אבהו", "בן", "זוטרתי", "אמר", "רב", "יהודה", "בר", "זבידא", "בקשו", "לקבוע", "פרשת", "בלק", "בקריאת", "שמע", "ומפני", "מה", "לא", "קבעוה", "משום", "טורח", "צבור"]
def paragraph15 : List String := ["מ\"ט", "אילימא", "משום", "דכתיב", "בה", "(במדבר", "כג,", "כב)", "אל", "מוציאם", "ממצרים", "לימא", "פרשת", "רבית", "ופרשת", "משקלות", "דכתיב", "בהן", "יציאת", "מצרים"]
def paragraph16 : List String := ["אלא", "אמר", "ר'", "יוסי", "בר", "אבין", "משום", "דכתיב", "בה", "האי", "קרא", "(במדבר", "כד,", "ט)", "כרע", "שכב", "כארי", "וכלביא", "מי", "יקימנו"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev wouldFix (hasTheme burden : Bool) : Bool := hasTheme && !burden
abbrev themes (exodus lieDownAndRise : Bool) : Nat := (if exodus then 1 else 0) + (if lieDownAndRise then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yehudah-b-zebida» then decide ((words.drop 5).take 5 = ["אמר", "רב", "יהודה", "בר", "זבידא"]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 44).take 5 = ["אמר", "ר'", "יוסי", "בר", "אבין"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rebbi-yehudah-b-zebida» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 16).take 7 = ["ומפני", "מה", "לא", "קבעוה", "משום", "טורח", "צבור"]) ∧
    (wouldFix t true = false ∧ wouldFix true false = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rebbi-yehudah-b-zebida» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 49).take 5 = ["משום", "דכתיב", "בה", "האי", "קרא"]) ∧
    (themes true true = 2 ∧ themes true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BalaksPassageInTheShema

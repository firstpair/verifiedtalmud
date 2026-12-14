import VerifiedTalmud.Catalog
/-! 36b:5–6. The first flag marks impure second tithe, the second that it is in Jerusalem. “Carrying” in the verse means eating; impure tithe cannot be eaten, so it is redeemed even in Jerusalem. The first flag marks first fruits, the second second tithe. The tanna who uses second tithe for matza is Rabbi Akiva, and he excludes first fruits by “in all your dwellings”, since they are eaten only in Jerusalem. -/
namespace Talmud.BikkurimExcludedFromMatza
open Catalog

def paragraph5 : List String := ["ואין", "שאת", "אלא", "אכילה", "שנאמר", "(בראשית", "מג,", "לד)", "וישא", "משאת", "מאת", "פניו"]
def paragraph6 : List String := ["מאן", "שמעת", "ליה", "דאמר", "במעשר", "שני", "נפיק", "ביה", "רבי", "עקיבא", "וקממעיט", "להו", "לביכורים", "מבכל", "מושבותיכם", "שמע", "מינה", "הדר", "ביה"]

def words : List String := paragraph5 ++ paragraph6
abbrev redeemable (impure _inJerusalem : Bool) := impure
abbrev fulfilsMatzaWith (bikkurim _secondTithe : Bool) := !bikkurim

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 18).take 4 = ["נפיק", "ביה", "רבי", "עקיבא"]) else
  false

theorem textualCase (j : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 4 = ["ואין", "שאת", "אלא", "אכילה"]) ∧
    (redeemable true j = true ∧ redeemable false j = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 22).take 5 = ["וקממעיט", "להו", "לביכורים", "מבכל", "מושבותיכם"]) ∧
    (fulfilsMatzaWith true s = false ∧ fulfilsMatzaWith false true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BikkurimExcludedFromMatza

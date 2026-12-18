import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 16b:11. One reading: Esau did not rebel during Abraham’s lifetime. The flag says Abraham is alive; the function marks the blessing seen in a son or grandson in Abraham’s days. The same passage tells that Jacob cooked lentils the day Abraham died. The other reading: Ishmael repented during Abraham’s lifetime. -/
namespace Talmud.EsauAndIshmaelInAbrahamsLifetime
open Catalog

def words : List String := ["דבר", "אחר", "שלא", "מרד", "עשו", "בימיו", "דבר", "אחר", "שעשה", "ישמעאל", "תשובה", "בימיו", "שלא", "מרד", "עשו", "בימיו", "מנלן", "דכתיב", "(בראשית", "כה,", "כט)", "ויבא", "עשו", "מן", "השדה", "והוא", "עיף", "ותנא", "אותו", "היום", "נפטר", "אברהם", "אבינו", "ועשה", "יעקב", "אבינו", "תבשיל", "של", "עדשים", "לנחם", "את", "יצחק", "אביו"]

abbrev blessedInLife (p : Person) (abrahamAlive : Bool) : Bool := abrahamAlive && (decide (p = «esau») || decide (p = «ishmael»))

def inPassage (p : Person) : Bool :=
  if p = «esau» then decide ((words.drop 4).take 1 = ["עשו"]) else
  if p = «ishmael» then decide ((words.drop 9).take 1 = ["ישמעאל"]) else
  if p = «abraham» then decide ((words.drop 31).take 1 = ["אברהם"]) else
  if p = «jacob» then decide ((words.drop 34).take 1 = ["יעקב"]) else
  false


def participant (p : Person) : Bool :=
  if p = «isaac» then decide ((words.drop 41).take 1 = ["יצחק"]) else
  false

theorem textualCase  :
    (participant «isaac» = true) ∧
    ((inPassage «esau» = true ∧
     inPassage «ishmael» = true ∧
     inPassage «abraham» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 2).take 4 = ["שלא", "מרד", "עשו", "בימיו"]) ∧
    (blessedInLife «esau» true = true ∧ blessedInLife «esau» false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «isaac» = true) ∧
    ((inPassage «esau» = true ∧
     inPassage «ishmael» = true ∧
     inPassage «abraham» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 8).take 4 = ["שעשה", "ישמעאל", "תשובה", "בימיו"]) ∧
    (blessedInLife «ishmael» true = true ∧ blessedInLife «ishmael» false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EsauAndIshmaelInAbrahamsLifetime

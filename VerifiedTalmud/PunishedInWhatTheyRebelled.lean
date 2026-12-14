import VerifiedTalmud.Catalog
/-! 10a:11–13. Organ 1 is strength, 2 the neck, 3 the hair and 4 the eyes. The list continues the statement that these men rebelled through the faculty in which they were punished. Absalom was caught by his hair and Zedekiah’s eyes were blinded. -/
namespace Talmud.PunishedInWhatTheyRebelled
open Catalog

def paragraph11 : List String := ["שמשון", "בכחו", "דכתיב", "(שופטים", "טז,", "יט)", "ויסר", "כחו", "מעליו"]
def paragraph12 : List String := ["שאול", "בצוארו", "דכתיב", "(שמואל", "א", "לא,", "ד)", "ויקח", "שאול", "את", "החרב", "ויפל", "עליה"]
def paragraph13 : List String := ["אבשלום", "בשערו", "כדבעינן", "למימר", "קמן", "צדקיה", "בעיניו", "דכתיב", "(מלכים", "ב", "כה,", "ז)", "ואת", "עיני", "צדקיהו", "עור"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev punishedBy (p : Person) : Nat := if p = «samson» then 1 else if p = «king-saul» then 2 else if p = «absalom» then 3 else if p = «zedekiah» then 4 else 0

def inPassage (p : Person) : Bool :=
  if p = «samson» then decide ((words.drop 0).take 2 = ["שמשון", "בכחו"]) else
  if p = «king-saul» then decide ((words.drop 9).take 2 = ["שאול", "בצוארו"]) else
  if p = «absalom» then decide ((words.drop 22).take 2 = ["אבשלום", "בשערו"]) else
  if p = «zedekiah» then decide ((words.drop 34).take 3 = ["ואת", "עיני", "צדקיהו"]) else
  false

theorem textualCase  :
    (inPassage «samson» = true ∧
     inPassage «king-saul» = true ∧
     inPassage «absalom» = true ∧
     inPassage «zedekiah» = true ∧
     (words.drop 0).take 3 = ["שמשון", "בכחו", "דכתיב"]) ∧
    (punishedBy «samson» = 1 ∧ punishedBy «king-saul» = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «samson» = true ∧
     inPassage «king-saul» = true ∧
     inPassage «absalom» = true ∧
     inPassage «zedekiah» = true ∧
     (words.drop 22).take 5 = ["אבשלום", "בשערו", "כדבעינן", "למימר", "קמן"]) ∧
    (punishedBy «absalom» = 3 ∧ punishedBy «zedekiah» = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PunishedInWhatTheyRebelled

import VerifiedTalmud.Catalog
/-! 92a:7. Rabbi Eliezer associates the three shoots with Abraham, Isaac and Jacob, three distinct figures in that order. The interpretation assigns the mothers and tribes to later images. The shoots themselves contain exactly the three patriarchs. -/
namespace Talmud.PatriarchsAsBranches
open Catalog

def words : List String := ["תניא", "רבי", "אליעזר", "אומר", "גפן", "זה", "העולם", "שלשה", "שריגים", "זה", "אברהם", "יצחק", "ויעקב", "והיא", "כפורחת", "עלתה", "נצה", "אלו", "האמהות", "הבשילו", "אשכלותיה", "ענבים", "אלו", "השבטים"]

def shoots : List Person := [«abraham»,«isaac»,«jacob»]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 1).take 2 = ["רבי", "אליעזר"]) else
  if p = «abraham» then decide ((words.drop 10).take 1 = ["אברהם"]) else
  if p = «isaac» then decide ((words.drop 11).take 1 = ["יצחק"]) else
  if p = «jacob» then decide ((words.drop 12).take 1 = ["ויעקב"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 4).take 9 = ["גפן", "זה", "העולם", "שלשה", "שריגים", "זה", "אברהם", "יצחק", "ויעקב"]) ∧
    (shoots.Nodup ∧ shoots.length = 3 ∧ shoots[1]? = some «isaac») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Person) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 17).take 2 = ["אלו", "האמהות"] ∧
     (words.drop 22).take 2 = ["אלו", "השבטים"]) ∧
    (p ∈ shoots ↔ p = «abraham» ∨ p = «isaac» ∨ p = «jacob») := by
  refine ⟨by decide, ?_⟩
  simp [shoots]

end Talmud.PatriarchsAsBranches

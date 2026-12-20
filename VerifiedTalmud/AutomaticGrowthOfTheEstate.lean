import VerifiedTalmud.Catalog
/-! 52a:5, 52a:8. Rabbi Abba answers the challenge from Shmuel by the marriage-contract exception. A condition inheriting that treatment excludes later growth from the base as well. Compare the accessible assets before applying any debt ceiling. The next side includes grain maturing and dates developing by themselves. For the claims listed here, even adding that growth to other subsequent improvement leaves the eligible base unchanged. -/
namespace Talmud.AutomaticGrowthOfTheEstate
open Catalog

def paragraph5 : List String := ["ולא", "הבנות", "במזונותיהן:", "מ\"ט", "תנאי", "כתובה", "ככתובה", "דמי:"]
def paragraph8 : List String := ["וכולם", "אין", "נוטלין", "בשבח:"]
def context52ap4 : List String := ["ולא", "האשה", "בכתובתה", "איני", "והאמר", "שמואל", "בעל", "חוב", "גובה", "את", "השבח", "א\"ר", "אבא", "מקולי", "כתובה", "שנו", "כאן:"]
def context52ap3 : List String := ["ואינו", "נוטל", "בשבח", "דכתיב", "(דברים", "כא,", "יז)", "בכל", "אשר", "ימצא", "לו", "ולא", "בראוי", "כבמוחזק", "דכתיב", "בכל", "אשר", "ימצא", "לו"]
def context52bp1 : List String := ["לאיתויי", "שבחא", "דממילא", "חפורה", "והוו", "שובלי", "שלפופי", "והוו", "תמרי:"]
def words : List String := paragraph5 ++ paragraph8

def claimBase (limited : Bool) (estate growth : Nat) := if limited then estate else estate + growth
def daughters (estate growth : Nat) := claimBase true estate growth

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((context52ap4.drop 4).take 2 = ["והאמר", "שמואל"]) else
  if p = «rabbi-abba» then decide ((context52ap4.drop 11).take 2 = ["א\"ר", "אבא"]) else
  false

theorem contract (e g : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 4).take 4 = ["תנאי", "כתובה", "ככתובה", "דמי:"]) ∧
    (claimBase false e g - daughters e g = g ∧ (daughters e g < claimBase false e g ↔ 0 < g)) := by
  refine ⟨by decide, ?_⟩
  simp [claimBase, daughters] <;> omega

theorem natural (e work natural : Nat) :
    ((context52ap3.drop 11).take 3 = ["ולא", "בראוי", "כבמוחזק"] ∧
     (context52bp1.drop 0).take 3 = ["לאיתויי", "שבחא", "דממילא"] ∧
     (words.drop 8).take 4 = ["וכולם", "אין", "נוטלין", "בשבח:"]) ∧
    (claimBase true e (work + natural) = claimBase true e work ∧ e + work + natural - claimBase true e (work + natural) = work + natural) := by
  refine ⟨by decide, ?_⟩
  simp [claimBase] <;> omega

end Talmud.AutomaticGrowthOfTheEstate
